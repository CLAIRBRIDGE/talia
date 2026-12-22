#!/usr/bin/env bun
import { execFileSync } from "node:child_process";
import { statSync } from "node:fs";
import { resolve } from "node:path";
import { parseArgs } from "node:util";

export const FLOOR = "2.31";

export function hostTarget() {
  const host = execFileSync("rustc", ["-vV"], { encoding: "utf8" })
    .match(/^host: (.+)$/m)?.[1]
    .trim();
  if (!host) throw new Error("rustc -vV did not report a host target");
  return host;
}

export function isLinuxGnu(target: string) {
  return target.endsWith("-unknown-linux-gnu");
}

export function buildCommand(target: string, extra: string[] = []) {
  const linux = isLinuxGnu(target);
  const triple = linux ? target + "." + FLOOR : target;
  return ["cargo", linux ? "zigbuild" : "build", "--release", "--locked", "--offline", "--target", triple, ...extra];
}

export function requiredVersions(output: string) {
  const found = new Set<string>();
  let references = false;
  for (const line of output.split(/\r?\n/)) {
    if (/^\S/.test(line)) references = line.startsWith("Version References:");
    else if (references) for (const match of line.matchAll(/\bGLIBC_(\d+(?:\.\d+)*)\b/g)) found.add(match[1]);
  }
  return found;
}

function compare(left: string, right: string) {
  const a = left.split(".").map(Number);
  const b = right.split(".").map(Number);
  for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
  return a.length - b.length;
}

export function highestVersion(output: string, floor = FLOOR) {
  if (!/^\d+(\.\d+)*$/.test(floor)) throw new Error("invalid glibc floor: " + floor);
  const versions = Array.from(requiredVersions(output)).sort(compare);
  if (!versions.length) throw new Error("no GLIBC version found (not a Linux GNU binary?)");
  const newer = versions.filter((version) => compare(version, floor) > 0);
  if (newer.length) throw new Error("needs GLIBC_" + newer.join(", GLIBC_") + ", above the floor " + floor);
  return versions[versions.length - 1];
}

export function check(binary: string, floor = FLOOR) {
  if (!statSync(binary, { throwIfNoEntry: false })?.isFile()) throw new Error(binary + ": no such file");
  const output = execFileSync("objdump", ["-p", resolve(binary)], {
    encoding: "utf8",
    env: { ...process.env, LC_ALL: "C" },
  });
  console.log(binary + ": highest GLIBC version " + highestVersion(output, floor) + " (floor " + floor + ")");
}

export function buildArgs(args: string[], host = hostTarget) {
  let target: string | undefined;
  const extra: string[] = [];
  for (let i = 0; i < args.length; i++) {
    const option = args[i];
    if (option === "--") {
      extra.push(...args.slice(i));
      break;
    }
    if (option === "--target" || option.startsWith("--target=")) {
      if (target) throw new Error("duplicate --target");
      target = option === "--target" ? args[++i] : option.slice("--target=".length);
      if (!target || target.startsWith("-")) throw new Error("missing target triple");
    } else extra.push(option);
  }
  return buildCommand(target ?? host(), extra);
}

function main([command, ...args]: string[]) {
  if (command === "build") {
    const result = Bun.spawnSync(buildArgs(args), {
      cwd: resolve(import.meta.dir, "../.."),
      stdout: "inherit",
      stderr: "inherit",
    });
    return result.exitCode;
  }
  if (command === "check") {
    const { values, positionals } = parseArgs({
      args,
      options: { floor: { type: "string" } },
      allowPositionals: true,
    });
    if (positionals.length === 1) {
      check(positionals[0], values.floor);
      return 0;
    }
  }
  throw new Error("usage: glibc_floor.ts build [--target TRIPLE] [CARGO_ARGS...] | check BINARY [--floor VERSION]");
}

if (import.meta.main) {
  try {
    process.exitCode = main(Bun.argv.slice(2));
  } catch (error) {
    console.error(error instanceof Error ? error.message : error);
    process.exitCode = 1;
  }
}
