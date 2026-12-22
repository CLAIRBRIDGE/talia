import { execFileSync } from "node:child_process";
import { appendFileSync, lstatSync, readdirSync, realpathSync } from "node:fs";
import { join } from "node:path";
import { type Environment, gateMatrix } from "../ci/runners.ts";
import { installation } from "./cache.ts";

const sha256 = /^[a-f0-9]{64}$/;
const positive = /^[1-9][0-9]*$/;
function value(env: Environment, field: string, pattern: RegExp) {
  const text = env[field];
  if (!text || !pattern.test(text)) throw Error(`Invalid Z3 handoff field ${field}`);
  return text;
}

export function receipt(env: Environment, digest: string, host = process.platform, arch = process.arch) {
  const platform = `${host === "darwin" ? "macos" : host}-${arch}`;
  const runner = gateMatrix(platform).include[0];
  if (platform !== env.Z3_PLATFORM || runner.burst !== env.Z3_RUNNER || env.Z3_TRUSTED !== "true") {
    throw Error("Z3 handoff requires the same trusted Blacksmith platform");
  }
  if (!sha256.test(digest)) throw Error("Invalid Z3 archive digest");
  return Bun.SHA256.hash(
    JSON.stringify([
      "gate-release-z3-v1",
      platform,
      runner.burst,
      value(env, "GITHUB_REPOSITORY_ID", positive),
      value(env, "GITHUB_RUN_ID", positive),
      value(env, "GITHUB_RUN_ATTEMPT", positive),
      value(env, "GITHUB_SHA", /^[a-f0-9]{40}$/),
      value(env, "GITHUB_REF", /^refs\/heads\/[^\r\n]+$/),
      digest,
    ]),
    "hex",
  );
}

export function artifact(env: Environment) {
  const id = env.Z3_ARTIFACT;
  const proof = env.Z3_RECEIPT;
  if (env.Z3_TRUSTED !== "true") {
    if (env.Z3_MODE || id || proof)
      throw Error("Unexpected Z3 handoff outside trusted Blacksmith release qualification");
    return;
  }
  if (env.Z3_MODE === "normal" && !id && !proof) return;
  if (env.Z3_MODE !== "source" || !id || !positive.test(id) || !proof || !sha256.test(proof))
    throw Error("Missing or invalid Z3 handoff from the release build");
  return id;
}

const env = process.env;
function output(name: string, result: string) {
  appendFileSync(value(env, "GITHUB_OUTPUT", /^\/[^\r\n]+$/), `${name}=${result}\n`);
}

async function fileDigest(path: string) {
  const file = lstatSync(path);
  if (!file.isFile() || !file.size || file.size > 2 ** 31) throw Error("Invalid Z3 archive for release qualification");
  const digest = new Bun.CryptoHasher("sha256");
  for await (const chunk of Bun.file(path).stream()) digest.update(chunk);
  return digest.digest("hex");
}

function archive(op: "pack" | "unpack", path: string, extra: Record<string, string>) {
  execFileSync("python3", ["-B", "scripts/z3/z3_r2.py", op, "release"], {
    env: { ...env, ...extra, Z3_GATE_FILE: path },
    stdio: "inherit",
  });
}

async function pack() {
  if (env.GITHUB_JOB !== "gate" || env.Z3_TRUSTED !== "true") throw Error("Unexpected Z3 producer");
  const folders = [...new Bun.Glob("target/release/build/z3-sys-*").scanSync({ onlyFiles: false })].filter(
    (folder) => installation(folder) !== undefined,
  );
  if (folders.length > 1) throw Error("Ambiguous release Z3 installation");
  if (!folders.length || installation(folders[0]) !== "source") {
    output("mode", "normal");
    return;
  }
  const path = join(value(env, "RUNNER_TEMP", /^\/[^\r\n]+$/), "gate-z3.zip");
  archive("pack", path, { Z3_GATE_FOLDER: folders[0] });
  output("receipt", receipt(env, await fileDigest(path)));
  output("mode", "source");
}

async function unpack() {
  if (env.GITHUB_JOB !== "hooks" || !artifact(env)) throw Error("Unexpected Z3 consumer");
  const temp = value(env, "RUNNER_TEMP", /^\/[^\r\n]+$/);
  const folder = join(temp, "gate-z3");
  const path = join(folder, "gate-z3.zip");
  const files = readdirSync(folder);
  if (files.length !== 1 || files[0] !== "gate-z3.zip")
    throw Error("Expected exactly one gate-z3.zip from the release job");
  const digest = await fileDigest(path);
  if (env.Z3_RECEIPT !== receipt(env, digest)) throw Error("Z3 archive digest or run identity does not match");
  const cache = value(env, "TALIA_PREBUILT_Z3_DIR", /^\/[^\r\n]+$/);
  if (readdirSync(cache).length || !realpathSync(cache).startsWith(`${realpathSync(temp)}/`))
    throw Error("Expected fresh job-local Z3 directory");
  archive("unpack", path, { Z3_GATE_DIGEST: digest });
  const keys = readdirSync(cache);
  if (keys.length !== 1 || !sha256.test(keys[0])) throw Error("Expected one Z3 installation for release qualification");
  appendFileSync(value(env, "GITHUB_ENV", /^\/[^\r\n]+$/), `TALIA_GATE_Z3_KEY=${keys[0]}\n`);
}

if (import.meta.main) {
  switch (Bun.argv[2]) {
    case "pack":
      await pack();
      break;
    case "check": {
      const id = artifact(env);
      if (id) output("id", id);
      break;
    }
    case "unpack":
      await unpack();
      break;
    default:
      throw Error("Expected pack, check or unpack");
  }
}
