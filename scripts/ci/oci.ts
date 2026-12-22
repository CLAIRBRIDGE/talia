import { execFileSync, spawnSync } from "node:child_process";
import { appendFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";

const repository = "CLAIRBRIDGE/talia";
const image = "ghcr.io/clairbridge/talia";
const targets = { "linux-amd64": "x86_64-unknown-linux-gnu", "linux-arm64": "aarch64-unknown-linux-gnu" } as const;

function required(name: string) {
  const value = process.env[name];
  if (!value) throw Error(`Missing ${name}`);
  return value;
}

function command(program: string, ...args: string[]) {
  return execFileSync(program, args, { encoding: "utf8", stdio: ["ignore", "pipe", "inherit"] }).trim();
}

function publishedVersion() {
  const event = JSON.parse(readFileSync(required("GITHUB_EVENT_PATH"), "utf8"));
  const tag = required("GITHUB_REF_NAME");
  const sha = required("GITHUB_SHA");
  if (
    required("GITHUB_EVENT_NAME") !== "release" ||
    event.action !== "published" ||
    required("GITHUB_REPOSITORY") !== repository ||
    event.repository?.private !== false ||
    event.repository.full_name !== repository ||
    required("GITHUB_REF") !== `refs/tags/${tag}` ||
    !/^v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/.test(tag) ||
    !/^[a-f0-9]{40}$/.test(sha) ||
    !Number.isSafeInteger(event.release?.id)
  ) {
    throw Error(`Expected a published stable release of ${repository}`);
  }
  if (command("git", "rev-parse", "HEAD") !== sha || command("git", "rev-parse", `refs/tags/${tag}^{commit}`) !== sha) {
    throw Error(`The checked out commit and release tag must both match ${sha}`);
  }
  const published = JSON.parse(command("gh", "api", `repos/${repository}/releases/tags/${tag}`));
  for (const release of [event.release, published]) {
    if (
      release.tag_name !== tag ||
      release.id !== event.release.id ||
      release.draft !== false ||
      release.prerelease !== false ||
      !release.published_at
    ) {
      throw Error("Release is missing, replaced, unpublished or a prerelease");
    }
  }
  return tag.slice(1);
}

function download(version: string) {
  const platform = required("PLATFORM");
  if (platform !== "linux-amd64" && platform !== "linux-arm64") throw Error(`Unexpected platform ${platform}`);
  const stem = `talia-${version}-${targets[platform]}`;
  const dir = join(required("RUNNER_TEMP"), "assets");
  mkdirSync(dir);
  command(
    "gh",
    "release",
    "download",
    `v${version}`,
    "--repo",
    repository,
    "--dir",
    dir,
    "--pattern",
    "SHA256SUMS",
    "--pattern",
    `${stem}.manifest.json`,
    "--pattern",
    `${stem}.tar.gz`,
  );
}

function assemble(version: string, temp: string) {
  const list = "localhost/talia:publish";
  command("podman", "manifest", "create", list);
  for (const platform of Object.keys(targets)) {
    const source = `localhost/talia:${platform}`;
    command("podman", "load", "--input", join(temp, "image", `${platform}.tar`));
    const identity = command(
      "podman",
      "image",
      "inspect",
      source,
      "--format",
      '{{.Os}}-{{.Architecture}} {{index .Labels "org.opencontainers.image.revision"}} {{index .Labels "org.opencontainers.image.version"}}',
    );
    if (identity !== [platform, required("GITHUB_SHA"), version].join(" "))
      throw Error(`Unexpected image identity for ${platform}`);
    command("podman", "manifest", "add", list, `containers-storage:${source}`);
  }
  const index = JSON.parse(command("podman", "manifest", "inspect", list));
  const members = index.manifests.map(
    ({ platform }: { platform: { os: string; architecture: string } }) => `${platform.os}-${platform.architecture}`,
  );
  if (members.sort().join(",") !== "linux-amd64,linux-arm64")
    throw Error("Expected exactly two native Linux architectures");
  return list;
}

// Only a registry response identifying an absent tag permits a write.
// A missing credential, transport failure or ambiguous response must stop here.
function requireUnusedTag(destination: string, auth: string) {
  const result = spawnSync("skopeo", ["inspect", "--raw", "--authfile", auth, destination], { encoding: "utf8" });
  if (result.error) throw result.error;
  if (result.status === 0) throw Error(`Refusing to replace ${destination}`);
  if (
    result.signal ||
    /unauthorized|forbidden|denied|timeout|timed out/i.test(result.stderr) ||
    !/\b(manifest|name)[ _]unknown\b/i.test(result.stderr.trim().split("\n").at(-1) ?? "")
  ) {
    throw Error(`Cannot verify registry tag availability: ${result.stderr}`);
  }
}

function publish(version: string) {
  const token = required("GH_TOKEN");
  delete process.env.GH_TOKEN;
  const temp = required("RUNNER_TEMP");
  const list = assemble(version, temp);
  const dir = mkdtempSync(join(temp, "registry-"));
  const auth = join(dir, "auth.json");
  const destination = `docker://${image}:${version}`;
  try {
    execFileSync(
      "podman",
      ["login", "--authfile", auth, "--username", required("GITHUB_ACTOR"), "--password-stdin", "ghcr.io"],
      { input: `${token}\n` },
    );
    requireUnusedTag(destination, auth);
    const digest = join(temp, "index.digest");
    command(
      "podman",
      "manifest",
      "push",
      "--all",
      "--format",
      "oci",
      "--authfile",
      auth,
      "--digestfile",
      digest,
      list,
      destination,
    );
    const id = readFileSync(digest, "utf8").trim();
    if (!/^sha256:[a-f0-9]{64}$/.test(id)) throw Error("Missing OCI index digest");
    appendFileSync(
      required("GITHUB_STEP_SUMMARY"),
      `Published \`${image}:${version}\` for linux/amd64 and linux/arm64. Index \`${id}\`\n`,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  const version = publishedVersion();
  if (process.argv[2] === "download") download(version);
  else if (process.argv[2] === "publish") publish(version);
  else throw Error("Expected download or publish");
}
