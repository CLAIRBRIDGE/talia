import { afterEach, beforeEach, expect, test } from "bun:test";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import {
  copyReleaseDocuments,
  RELEASE_DOCUMENTS,
  ROOT,
  readmeExcerpt,
  releaseBuildEnvironment,
  rootPackage,
  stageBinary,
} from "./build_release.ts";
import { type CargoPackage, packageLicenseTexts, readNotice, thirdPartyNotices } from "./notices.ts";
import { SUPPLEMENT } from "./provenance.ts";

let root: string;
beforeEach(() => {
  root = realpathSync(mkdtempSync(join(tmpdir(), "talia-build-release-")));
});
afterEach(() => rmSync(root, { recursive: true, force: true }));

function cargoPackage(
  id: string,
  name: string,
  version: string,
  license: string | null,
  files: Record<string, string> = {},
  license_file?: string,
): CargoPackage {
  const directory = join(root, id);
  mkdirSync(directory);
  for (const [file, text] of Object.entries(files)) writeFileSync(join(directory, file), text);
  return {
    id,
    name,
    version,
    license,
    license_file,
    manifest_path: join(directory, "Cargo.toml"),
  };
}

test("the supplement removes exactly the full Nextest invocation from the standalone release profile", () => {
  const plan = (profile: string) => {
    const listed = Bun.spawnSync(["bun", "scripts/conformance/check_conformance.ts", "--profile", profile, "--list"], {
      cwd: ROOT,
    });
    expect(listed.exitCode, listed.stderr.toString()).toBe(0);
    return listed.stdout.toString().trim().split("\n");
  };
  const release = plan("release");
  const rust = release.filter((line) => line.startsWith("rust: "));
  expect(rust).toEqual(["rust: cargo nextest run --release --locked --offline --profile full"]);
  const supplement = plan("release-supplement");
  expect(supplement).toEqual(release.filter((line) => !rust.includes(line)));
  expect(supplement.map((line) => line.split(":")[0])).toEqual(SUPPLEMENT);
  const recipe = readFileSync(join(ROOT, "justfile"), "utf8").split("test-default:\n")[1].split("\n")[0].trim();
  expect(recipe.replace(" --no-fail-fast", "")).toBe(rust[0].slice("rust: ".length).replace(" --offline", ""));
});

test("local qualification produces evidence and publication requires all signed platforms", () => {
  const recipe = readFileSync(join(ROOT, "justfile"), "utf8")
    .split("qualify-release CONFORMANCE_OUT=")[1]
    .split("\n\n")[0];
  expect(recipe).toContain("bun scripts/release/qualify.ts local --out");
  const workflow = readFileSync(join(ROOT, ".github/workflows/release.yml"), "utf8");
  expect(workflow).toContain("verify --min-tier release --require-platforms");
  expect(workflow).not.toContain("LINUX_SUITE");
});

test("a binary with a hook never reaches staging", () => {
  const target = "aarch64-apple-darwin";
  const destination = join(root, "release/talia");
  mkdirSync(dirname(destination));
  expect(() =>
    stageBinary(target, destination, {
      runCommand(command, options) {
        if (options?.capture) return "/toolchain";
        expect(command).toEqual(["cargo", "build", "--release", "--locked", "--offline", "--target", target]);
        const binary = join(String(options?.env?.CARGO_TARGET_DIR), target, "release/talia");
        mkdirSync(dirname(binary), { recursive: true });
        writeFileSync(binary, "x\0TALIA_TEST_LEVEL_DAMAGE\0");
        return "";
      },
    }),
  ).toThrow("TALIA_TEST_LEVEL_DAMAGE");
  expect(existsSync(destination)).toBe(false);
  expect(readdirSync(root)).toEqual(["release"]);
});

test("macOS packaging pins the target and checks the linked minimum before copying", () => {
  const target = "aarch64-apple-darwin";
  const destination = join(root, "release/talia");
  mkdirSync(dirname(destination));
  const build = (headers: string) => {
    let binary = "";
    stageBinary(target, destination, {
      environment: { MACOSX_DEPLOYMENT_TARGET: "15.0", CMAKE_OSX_DEPLOYMENT_TARGET: "14.0" },
      runCommand(command, options) {
        if (command[0] === "rustc") return "/toolchain";
        if (command[0] === "cargo") {
          expect(options?.env?.MACOSX_DEPLOYMENT_TARGET).toBe("13.3");
          expect(options?.env).not.toHaveProperty("CMAKE_OSX_DEPLOYMENT_TARGET");
          binary = join(String(options?.env?.CARGO_TARGET_DIR), target, "release/talia");
          mkdirSync(dirname(binary), { recursive: true });
          writeFileSync(binary, "new");
          return "";
        }
        expect(command).toEqual(["otool", "-arch", "arm64", "-l", binary]);
        expect(options?.capture).toBe(true);
        expect(existsSync(destination)).toBe(false);
        return headers;
      },
    });
  };
  const valid = "Load command 9\n       cmd LC_BUILD_VERSION\n  platform 1\n       sdk 15.0\n     minos 13.3\n";
  for (const bad of [
    "",
    valid.replace("13.3", "13.0"),
    valid.replace("13.3", "14.0"),
    valid.replace("platform 1", "platform 2"),
    valid + valid,
  ]) {
    expect(() => build(bad)).toThrow("LC_BUILD_VERSION");
    expect(existsSync(destination)).toBe(false);
  }
  build(valid);
  expect(readFileSync(destination, "utf8")).toBe("new");
});

test("package builds ignore restored targets and check the GLIBC floor before staging", () => {
  const target = "x86_64-unknown-linux-gnu";
  const destination = join(root, "release/talia");
  mkdirSync(dirname(destination));
  const cached = join(root, "cached");
  const old = join(cached, target, "release/talia");
  mkdirSync(dirname(old), { recursive: true });
  writeFileSync(old, "old");
  let checked: string | undefined;
  stageBinary(target, destination, {
    environment: {
      CARGO_TARGET_DIR: cached,
      CARGO_BUILD_BUILD_DIR: cached,
      MACOSX_DEPLOYMENT_TARGET: "15.0",
      CMAKE_OSX_DEPLOYMENT_TARGET: "14.0",
    },
    runCommand(command, options) {
      if (options?.capture) return "/toolchain";
      expect(command).toEqual([
        "cargo",
        "zigbuild",
        "--release",
        "--locked",
        "--offline",
        "--target",
        `${target}.2.31`,
      ]);
      const fresh = String(options?.env?.CARGO_TARGET_DIR);
      expect(options?.env).not.toHaveProperty("CARGO_BUILD_BUILD_DIR");
      expect(options?.env).not.toHaveProperty("MACOSX_DEPLOYMENT_TARGET");
      expect(options?.env).not.toHaveProperty("CMAKE_OSX_DEPLOYMENT_TARGET");
      expect(readdirSync(fresh)).toEqual([]);
      const binary = join(fresh, target, "release/talia");
      mkdirSync(dirname(binary), { recursive: true });
      writeFileSync(binary, "new");
      return "";
    },
    checkGlibc(binary) {
      expect(existsSync(destination)).toBe(false);
      checked = readFileSync(binary, "utf8");
    },
  });
  expect(checked).toBe("new");
  expect(readFileSync(destination, "utf8")).toBe("new");
  expect(readFileSync(old, "utf8")).toBe("old");
  if (process.platform !== "win32") expect(statSync(destination).mode & 0o777).toBe(0o755);
  expect(readdirSync(root).sort()).toEqual(["cached", "release"]);
});

test("the standalone checker rejects a successful command reporting the wrong version", () => {
  const python = Bun.which("python3");
  if (!python) throw new Error("python3 is required to run the standalone checker");
  const binary = join(root, "talia");
  const report = join(root, "report");
  writeFileSync(binary, '#!/bin/sh\necho "Talia 0.0.1 (wrong version)"\n', {
    mode: 0o755,
  });
  const metadata = {
    workspace_members: ["member"],
    packages: [{ id: "member", name: "talia", version: "1.0.0" }],
  };
  writeFileSync(
    join(root, "cargo"),
    `#!/bin/sh\n[ "$*" = "metadata --locked --offline --no-deps --format-version 1" ] || exit 1\necho '${JSON.stringify(metadata)}'\n`,
    { mode: 0o755 },
  );
  const result = Bun.spawnSync(
    [python, "-B", "scripts/conformance/validate_binary.py", "--binary", binary, "--out", report],
    { cwd: ROOT, env: { ...process.env, PATH: root } },
  );
  expect(result.exitCode).not.toBe(0);
  expect(result.stderr.toString()).toContain("binary smoke check failed: ['--version']: Talia 0.0.1 (wrong version)");
  expect(existsSync(join(report, "binary.json"))).toBe(false);
});

test("the root package must be the only talia workspace member", () => {
  const member = cargoPackage("member", "talia", "1.0.0", "MIT");
  const dependency = cargoPackage("dep", "talia", "0.9.0", "MIT");
  const packages = [dependency, member];
  expect(rootPackage({ packages, workspace_members: ["member"] })).toEqual(member);
  expect(() => rootPackage({ packages, workspace_members: [] })).toThrow("found 0");
  expect(() => rootPackage({ packages, workspace_members: ["member", "dep"] })).toThrow("found 2");
});

test("the Z3 source helper uses its nested license", () => {
  const source = cargoPackage("z3-src", "z3-src", "504.1.0", "MIT");
  const directory = join(root, "z3-src/z3");
  mkdirSync(directory);
  writeFileSync(join(directory, "LICENSE.txt"), "SOURCE MIT");
  const bindings = cargoPackage("z3-sys", "z3-sys", "0.14.2", "MIT", {
    "LICENSE.txt": "BINDINGS MIT",
  });
  expect(packageLicenseTexts(source)).toEqual([["z3/LICENSE.txt", "SOURCE MIT"]]);
  expect(packageLicenseTexts(bindings)).toEqual([["LICENSE.txt", "BINDINGS MIT"]]);
});

test("release remaps source paths without splitting encoded flags", () => {
  const env = {
    CARGO_HOME: "cargo with spaces",
    CARGO_TARGET_DIR: "build",
    RUSTFLAGS: "--cfg ignored",
  };
  const encoded = {
    ...env,
    CARGO_ENCODED_RUSTFLAGS: '--cfg\x1fvalue="two words"',
  };
  const result = releaseBuildEnvironment(encoded, root, join(root, "rustup"));
  expect(result.CARGO_ENCODED_RUSTFLAGS?.split("\x1f")).toEqual([
    "--cfg",
    'value="two words"',
    `--remap-path-prefix=${root}=/talia`,
    `--remap-path-prefix=${join(root, "cargo with spaces/registry/src")}=/cargo/registry/src`,
    `--remap-path-prefix=${join(root, "cargo with spaces/git")}=/cargo/git`,
    `--remap-path-prefix=${join(root, "rustup")}=/rust-toolchain`,
    `--remap-path-prefix=${join(root, "build")}=/talia/target`,
  ]);
  expect(encoded.CARGO_ENCODED_RUSTFLAGS).toBe('--cfg\x1fvalue="two words"');
  const flags = releaseBuildEnvironment(env, root, join(root, "rustup"));
  expect(flags.CARGO_ENCODED_RUSTFLAGS?.split("\x1f").slice(0, 2)).toEqual(["--cfg", "ignored"]);
});

test("both spellings of a linked Cargo home are remapped even before Cargo creates subdirectories", () => {
  mkdirSync(join(root, "real"));
  symlinkSync(join(root, "real"), join(root, "linked"), "junction");
  const env = releaseBuildEnvironment(
    { CARGO_HOME: "linked", CARGO_ENCODED_RUSTFLAGS: "", RUSTFLAGS: "ignore" },
    root,
    join(root, "sysroot"),
  );
  const flags = env.CARGO_ENCODED_RUSTFLAGS?.split("\x1f");
  expect(flags).not.toContain("ignore");
  expect(flags).not.toContain("");
  for (const home of ["linked", "real"])
    expect(flags).toContain(`--remap-path-prefix=${join(root, home, "git")}=/cargo/git`);
});

test("the release build compiles Z3 from source", () => {
  const env = {
    TALIA_PREBUILT_Z3_DIR: "/cache",
    CMAKE: "/cache/cmake",
    PATH: "/bin",
  };
  const result = releaseBuildEnvironment(env, root, join(root, "rustup"));
  expect(result).not.toHaveProperty("TALIA_PREBUILT_Z3_DIR");
  expect(result).not.toHaveProperty("CMAKE");
  expect(result.PATH).toBe("/bin");
  expect(env).toHaveProperty("TALIA_PREBUILT_Z3_DIR");
});

test("the README excerpt has no bare heading and gives a first check", () => {
  const text = readmeExcerpt(
    "1.0.0",
    "# T\n\nFirst paragraph.\n\n## Build and try an example\n\n```sh\ncargo build\n```\n",
  );
  expect(text).toContain("First paragraph.");
  expect(text).not.toContain("Build and try an example");
  expect(text).not.toContain("cargo build");
  expect(text).toContain("talia check counter.tal");
  expect(text).toContain("    invariant small {");
});

test("the README excerpt skips the banner and link bar to keep two prose paragraphs", () => {
  const readme = [
    "[![Talia banner](banner.png)](https://talia.run/)",
    "[Documentation](https://talia.run/docs) / [Discord](https://discord.gg/example)",
    "First prose paragraph about Talia.",
    "Second prose paragraph about Z3 and the native checker.",
    "Can both ends reach `Established`?",
    "```talia fragment\nreach both_established { true }\n```\n",
  ].join("\n\n");
  const text = readmeExcerpt("1.0.0-beta.1", readme);
  expect(text).toContain("First prose paragraph about Talia.");
  expect(text).toContain("Second prose paragraph about Z3 and the native checker.");
  for (const token of [
    "Talia banner",
    "banner.png",
    "[Documentation]",
    "Can both ends reach",
    "reach both_established",
  ])
    expect(text).not.toContain(token);
});

test("the README excerpt skips HTML headers, media URLs and alert callouts", () => {
  const readme = [
    '<div align="center">\n  <p>Header</p>\n</div>',
    "https://github.com/user-attachments/assets/example",
    "> [!WARNING]\n> Beta notice.",
    "Talia intro paragraph.",
    "- First feature.\n- Second feature.",
    "## Get started",
  ].join("\n\n");
  const text = readmeExcerpt("0.7.0", readme);
  expect(text).toContain("Talia intro paragraph.");
  expect(text).toContain("- First feature.\n- Second feature.");
  for (const token of ["<div", "Header", "user-attachments", "[!WARNING]", "Beta notice", "Get started"])
    expect(text).not.toContain(token);
});

test("the repository README excerpt keeps the intro and feature summary", () => {
  const text = readmeExcerpt("1.0.0-beta.1");
  expect(text).toContain("Talia is a language for modeling systems of any kind");
  expect(text).toContain("- **Standalone binary, built-in engines.**");
  expect(text).toContain("Place the `talia` executable on PATH.");
  expect(text).not.toContain("talia.exe");
  for (const token of [
    "<div",
    "talia-wordmark",
    "user-attachments",
    "/film/",
    "[!WARNING]",
    "[!NOTE]",
    "handshake.gif",
    "reach both_established",
  ])
    expect(text).not.toContain(token);
});

test("notices carry sorted license texts without the root package", () => {
  const metadata = {
    packages: [
      cargoPackage("root", "talia", "0.1.0", "Apache-2.0", {
        LICENSE: "ROOT TEXT",
      }),
      cargoPackage("z", "Zulu", "2.0.0", null, {
        COPYING: "ZULU COPYING",
        "notes.txt": "skip",
      }),
      cargoPackage("a", "alpha", "1.0.0", "MIT OR Apache-2.0", {
        "LICENSE-MIT": "ALPHA MIT",
        "LICENSE-APACHE": "ALPHA APACHE",
      }),
      cargoPackage("b", "beta", "1.0.0", "MIT", { "terms.txt": "BETA TERMS" }, "terms.txt"),
    ],
  };
  const { text, packages } = thirdPartyNotices(
    metadata,
    "root",
    "Z3 LICENSE TEXT",
    "UI NOTICE TEXT",
    "LIB TEXT",
    "BAGS TEXT",
  );
  expect(packages.map((pkg) => pkg.name)).toEqual(["alpha", "beta", "Zulu"]);
  for (const expected of [
    "alpha 1.0.0 — MIT OR Apache-2.0",
    "Zulu 2.0.0 — NOASSERTION",
    "ALPHA MIT",
    "ALPHA APACHE",
    "BETA TERMS",
    "ZULU COPYING",
    "Z3 5.1.0 — MIT",
    "Z3 LICENSE TEXT",
    "UI NOTICE TEXT",
    "LIB TEXT",
    "BAGS TEXT",
  ])
    expect(text).toContain(expected);
  for (const omitted of ["ROOT TEXT", "talia 0.1.0", "skip"]) expect(text).not.toContain(omitted);
  expect(text.indexOf("alpha 1.0.0")).toBeLessThan(text.indexOf("ALPHA MIT"));
  expect(text.indexOf("ALPHA MIT")).toBeLessThan(text.indexOf("beta 1.0.0"));
});

test("a package without license text fails the release", () => {
  const metadata = {
    packages: [
      cargoPackage("root", "talia", "0.1.0", "MIT"),
      cargoPackage("n", "nolicense", "3.0.0", "MIT", { "README.md": "x" }),
    ],
  };
  expect(() => thirdPartyNotices(metadata, "root", "Z3", "UI", "LIB")).toThrow(
    "no license text found for package nolicense 3.0.0",
  );
});

const licenses = join(ROOT, "scripts/third_party/licenses");
const llvm = "Apache-2.0 WITH LLVM-exception";
const efi = "MIT OR Apache-2.0 OR LGPL-2.1-or-later";
test("a listed package without a license uses repository text", () => {
  const cases = [
    ["cranelift-isle", "0.135.7", llvm, ["Apache-2.0-WITH-LLVM-exception.txt"]],
    ["r-efi", "5.3.0", efi, ["r-efi-5.3.0-AUTHORS.txt", "Apache-2.0.txt", "LGPL-2.1-or-later.txt"]],
    ["r-efi", "6.0.0", efi, ["r-efi-6.0.0-AUTHORS.txt", "Apache-2.0.txt", "LGPL-2.1-or-later.txt"]],
  ] as const;
  for (const [name, version, license, files] of cases) {
    const pkg = cargoPackage(`${name}-${version}`, name, version, license);
    expect(packageLicenseTexts(pkg)).toEqual(files.map((file) => [file, readNotice(join(licenses, file))]));
  }
});

test("the license fallback requires the exact package version and declaration", () => {
  for (const [name, version, declaration] of [
    ["other-isle", "0.135.7", llvm],
    ["cranelift-isle", "0.135.8", llvm],
    ["cranelift-isle", "0.135.7", "Apache-2.0"],
  ]) {
    const pkg = cargoPackage(`${name}-${version}`, name, version, declaration);
    expect(() => packageLicenseTexts(pkg)).toThrow("no license text found");
  }
});

test("attribution alone does not supply a license", () => {
  for (const file of ["NOTICE", "AUTHORS"]) {
    const pkg = cargoPackage(file, "new-package", "1.0.0", "MIT", {
      [file]: "Attribution only; no license grant.",
    });
    expect(() => packageLicenseTexts(pkg)).toThrow("no license text found");
    expect(() => packageLicenseTexts({ ...pkg, license_file: file })).toThrow("no license text found");
  }
});

test("attribution is included beside the fallback grant", () => {
  const pkg = cargoPackage("isle", "cranelift-isle", "0.135.7", llvm, {
    NOTICE: "Attribution only.",
    AUTHORS: "Contributor list.",
  });
  const grant = "Apache-2.0-WITH-LLVM-exception.txt";
  expect(packageLicenseTexts(pkg)).toEqual([
    [grant, readNotice(join(licenses, grant))],
    ["AUTHORS", "Contributor list."],
    ["NOTICE", "Attribution only."],
  ]);
});

test("the declared license comes first and its text is not repeated as attribution", () => {
  const pkg = cargoPackage(
    "pkg",
    "pkg",
    "1.0.0",
    "MIT",
    { "LICENSE-MIT": "Grant\r\n", LICENCE: "Second", NOTICE: "Grant" },
    "LICENSE-MIT",
  );
  expect(packageLicenseTexts(pkg)).toEqual([
    ["LICENSE-MIT", "Grant"],
    ["LICENCE", "Second"],
  ]);
});

test("a notice file must exist and contain text", () => {
  const missing = join(root, "THIRD-PARTY.txt");
  expect(() => readNotice(missing)).toThrow("is missing");
  writeFileSync(missing, "  \n");
  expect(() => readNotice(missing)).toThrow("is empty");
  writeFileSync(missing, "UI TEXT\n");
  expect(readNotice(missing)).toBe("UI TEXT");
});

test("the changelog and known limits ship in the archive", () => {
  expect(RELEASE_DOCUMENTS).toEqual(["CHANGELOG.md", "docs/reference/known-limits.md"]);
  const staging = join(root, "staging");
  mkdirSync(staging);
  copyReleaseDocuments(ROOT, staging);
  for (const name of RELEASE_DOCUMENTS) {
    const source = readFileSync(join(ROOT, name));
    expect(source.toString().trim()).toBeTruthy();
    expect(readFileSync(join(staging, name))).toEqual(source);
  }
});

test("a missing release document fails the release", () => {
  writeFileSync(join(root, "CHANGELOG.md"), "x");
  expect(() => copyReleaseDocuments(root, join(root, "staging"))).toThrow(
    "release document docs/reference/known-limits.md is missing",
  );
});

test("the CLI requires --out and refuses to reuse an existing directory", () => {
  const run = (...args: string[]) =>
    Bun.spawnSync([process.execPath, join(import.meta.dir, "build_release.ts"), ...args]);
  expect(run("--help").exitCode).toBe(0);
  expect(run().exitCode).toBe(2);
  expect(run("--out", root).exitCode).toBe(1);
  expect(readdirSync(root)).toEqual([]);
});
