import { readdirSync, readFileSync, statSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";

export interface CargoPackage {
  id: string;
  name: string;
  version: string;
  manifest_path?: string;
  license?: string | null;
  license_file?: string | null;
}

export const Z3_VERSION = "5.1.0";
const licenseDirectory = join(import.meta.dir, "../third_party/licenses");
const licenses = /^(LICENSE|LICENCE|COPYING|UNLICENSE)/i;
const attributions = /^(NOTICE|AUTHORS)/i;
type LicenseText = [name: string, text: string];

export function readNotice(path: string) {
  if (!statSync(path, { throwIfNoEntry: false })?.isFile()) {
    throw new Error(
      `release: ${path} is missing; it lists the licenses of what is built into src/serve/ui.html and the release needs it`,
    );
  }
  const text = new TextDecoder("utf-8", { fatal: true }).decode(readFileSync(path)).replace(/\r\n?/g, "\n").trim();
  if (!text) throw new Error(`release: ${path} is empty`);
  return text;
}

function fallbackLicenses({ name, version, license }: CargoPackage, directory: string): LicenseText[] {
  if (name === "z3-src" && version === "504.1.0" && license === "MIT") {
    const path = join(directory, "z3/LICENSE.txt");
    if (statSync(path, { throwIfNoEntry: false })?.isFile()) return [["z3/LICENSE.txt", readNotice(path)]];
  }
  let files: string[] = [];
  if (name === "cranelift-isle" && version === "0.135.7" && license === "Apache-2.0 WITH LLVM-exception") {
    files = ["Apache-2.0-WITH-LLVM-exception.txt"];
  }
  if (
    name === "r-efi" &&
    ["5.3.0", "6.0.0"].includes(version) &&
    license === "MIT OR Apache-2.0 OR LGPL-2.1-or-later"
  ) {
    files = [`r-efi-${version}-AUTHORS.txt`, "Apache-2.0.txt", "LGPL-2.1-or-later.txt"];
  }
  return files.map((file) => [file, readNotice(join(licenseDirectory, file))]);
}

export function packageLicenseTexts(pkg: CargoPackage): LicenseText[] {
  const label = `${pkg.name} ${pkg.version}`;
  if (!pkg.manifest_path)
    throw new Error(`release: no manifest_path for package ${label}; cannot find its license text`);
  const directory = dirname(pkg.manifest_path);
  const files = statSync(directory, { throwIfNoEntry: false })?.isDirectory() ? readdirSync(directory).sort() : [];
  function texts(pattern: RegExp, declared?: string | null) {
    const paths = new Set<string>();
    if (declared && !attributions.test(basename(declared))) paths.add(resolve(directory, declared));
    for (const file of files) {
      if (pattern.test(file)) paths.add(resolve(directory, file));
    }
    const result: LicenseText[] = [];
    for (const path of paths) {
      if (!statSync(path, { throwIfNoEntry: false })?.isFile()) continue;
      const text = readFileSync(path, "utf8").replace(/\r\n?/g, "\n").trim();
      if (text) result.push([basename(path), text]);
    }
    return result;
  }
  let grants = texts(licenses, pkg.license_file);
  if (!grants.length) grants = fallbackLicenses(pkg, directory);
  if (!grants.length) {
    throw new Error(
      `release: no license text found for package ${label} in ${directory}; the release needs the full license text of every package`,
    );
  }
  const included = new Set(grants.map(([, text]) => text));
  return grants.concat(texts(attributions).filter(([, text]) => !included.has(text)));
}

function compare(left: string, right: string) {
  return left < right ? -1 : left > right ? 1 : 0;
}

export function thirdPartyNotices(
  metadata: { packages: CargoPackage[] },
  rootId: string,
  z3License: string,
  uiNotices: string,
  libraryLicense: string,
  tlaToolsLicense?: string,
) {
  const packages = metadata.packages
    .filter((pkg) => pkg.id !== rootId)
    .sort(
      (a, b) =>
        compare(a.name.toLowerCase(), b.name.toLowerCase()) || compare(a.version, b.version) || compare(a.id, b.id),
    );
  const rule = "=".repeat(78);
  const lines = [
    "THIRD-PARTY NOTICES",
    "",
    "Rust packages are generated from Cargo.lock through",
    "`cargo metadata --locked --offline`.",
    "Each package line shows the package-declared SPDX expression. The license",
    "files shipped with the package follow it.",
    "",
  ];
  for (const pkg of packages) {
    lines.push(rule, `${pkg.name} ${pkg.version} — ${pkg.license || "NOASSERTION"}`, "");
    for (const [name, text] of packageLicenseTexts(pkg)) lines.push(`--- ${name} ---`, text, "");
  }
  lines.push(
    rule,
    "Solver linked into Talia:",
    `Z3 ${Z3_VERSION} — MIT`,
    "https://github.com/Z3Prover/z3",
    "",
    z3License.trim(),
    "",
    rule,
    "Built into the Talia workbench page (src/serve/ui.html):",
    "",
    uiNotices.trim(),
    "",
    rule,
    "Built into talia from TLA+ CommunityModules (libraries/, and the module text",
    "in libraries/tla/community/):",
    "",
    libraryLicense.trim(),
    "",
  );
  if (tlaToolsLicense !== undefined) {
    lines.push(
      rule,
      "Built into talia from the TLA+ tools (the module Bags,",
      "libraries/tla/standard/Bags.tla):",
      "",
      tlaToolsLicense.trim(),
      "",
    );
  }
  return { text: lines.join("\n"), packages };
}
