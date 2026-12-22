import { readdirSync, readFileSync, statSync } from "node:fs";
import { isAbsolute, join, relative } from "node:path";

type Metadata = {
  "rust-build-meta": {
    "target-directory": string;
    "non-test-binaries": Record<string, { kind: string; path: string }[]>;
  };
  "rust-binaries": Record<string, { "binary-path": string }>;
};

// The Cargo archive contains build-script output including a static Z3.
// Require the executable inventory, and include only native runtime libraries.
export function runtimeFiles(dir: string) {
  const metadata = "target/nextest/binaries-metadata.json";
  const files = new Set([metadata, "target/nextest/cargo-metadata.json"]);
  const present = new Set<string>();
  for (const file of readdirSync(join(dir, "target"), { recursive: true, withFileTypes: true })) {
    if (!file.isFile()) continue;
    const path = relative(dir, join(file.parentPath, file.name));
    present.add(path);
    if (/^target\/nextest\/libdirs\/(?:host|target)\/lib[\w-]+-[0-9a-f]+\.(?:so|dylib)$/.test(path)) files.add(path);
  }
  if (!present.has(metadata)) throw Error("Missing Nextest metadata");
  const data: Metadata = JSON.parse(readFileSync(join(dir, metadata), "utf8"));
  const build = data["rust-build-meta"];
  const root = build["target-directory"];
  const binaries = Object.values(data["rust-binaries"]);
  if (!isAbsolute(root) || !binaries.length) throw Error("Missing Nextest test binaries");
  function include(path: string, library = false) {
    const allowed = library ? /^lib[\w-]+\.(?:so|dylib)$/ : /^[\w-]+$/;
    const parts = path.split("/");
    const name = parts.pop() ?? "";
    if (
      !allowed.test(name) ||
      /^libz3\b/i.test(name) ||
      !parts.length ||
      parts.some((p) => !/^[\w-]+$/.test(p) || ["build", "incremental", "nextest"].includes(p))
    )
      throw Error("Unsafe Nextest runtime path " + path);
    files.add("target/" + path);
  }
  for (const entry of binaries) {
    const path = entry["binary-path"];
    if (!isAbsolute(path)) throw Error("Missing absolute test binary path");
    include(relative(root, path));
  }
  for (const group of Object.values(build["non-test-binaries"])) {
    for (const { kind, path } of group) {
      if (kind === "bin-exe") include(path);
      else if (kind === "dylib" && /\.(so|dylib)$/.test(path)) include(path, true);
    }
  }
  for (const file of files) if (!present.has(file)) throw Error("Missing runtime file " + file);
  return [...files].sort();
}

export async function packRuntime(dir: string, path: string) {
  const files = runtimeFiles(dir);
  const tar = Bun.spawn(["tar", "-cf", "-", ...files], {
    cwd: dir,
    env: { ...process.env, COPYFILE_DISABLE: "1" },
    stdout: "pipe",
    stderr: "inherit",
  });
  // Bun supports zstd in addition to the compression formats in lib.dom.d.ts.
  const Compressor = CompressionStream as new (format: Bun.CompressionFormat) => CompressionStream;
  const compressed = tar.stdout.pipeThrough(new Compressor("zstd"));
  await Bun.write(path, new Response(compressed));
  if ((await tar.exited) !== 0) throw Error("Could not package Nextest runtime");
  return statSync(path).size;
}
