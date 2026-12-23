#!/usr/bin/env bun
import { readFileSync } from "node:fs";

const stable = /^v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;

export function newest(tags: Iterable<string>) {
  let best: string | undefined;
  for (const tag of tags) {
    if (stable.test(tag) && (!best || Bun.semver.order(tag.slice(1), best.slice(1)) > 0)) best = tag;
  }
  return best;
}

// gh api --paginate --slurp returns an array of pages. Manual rollback can
// choose an older release, and MODE=pin lets a protected main docs deploy pin a
// published stable release's verified installer and browser binary.
function siteTag(pages: unknown) {
  const { EVENT, TAG, GITHUB_REF, MODE } = process.env;
  const pin = MODE === "pin";
  if (!TAG || !stable.test(TAG)) throw Error("Expected a stable release tag");
  if (pin) {
    if (EVENT !== "workflow_dispatch" || GITHUB_REF !== "refs/heads/main")
      throw Error("Pinned docs deploy requires workflow_dispatch on refs/heads/main");
  } else {
    if (GITHUB_REF !== `refs/tags/${TAG}`) throw Error("Expected a stable tag matching the workflow ref");
    if (EVENT !== "release" && EVENT !== "workflow_dispatch") throw Error("Unexpected site event");
  }
  if (!Array.isArray(pages) || !pages.every(Array.isArray)) throw Error("Expected GitHub release pages");
  const tags = new Set<string>();
  for (const release of pages.flat()) {
    if (
      typeof release?.tag_name !== "string" ||
      typeof release.draft !== "boolean" ||
      typeof release.prerelease !== "boolean"
    )
      throw Error("Incomplete release metadata");
    if (release.draft || release.prerelease) continue;
    const date = release.published_at;
    if (
      typeof date !== "string" ||
      !Number.isFinite(Date.parse(date)) ||
      new Date(date).toISOString().replace(".000Z", "Z") !== date
    )
      throw Error("Expected a publication date");
    tags.add(release.tag_name);
  }
  if (!tags.has(TAG)) throw Error(`${TAG} is not a published stable release`);
  if (!pin) {
    const installer = readFileSync("scripts/install.sh", "utf8");
    const defaults = installer.split("\n").filter((line) => line.startsWith("version="));
    if (defaults.length !== 1 || defaults[0] !== "version=${TALIA_VERSION:-" + TAG.slice(1) + "}")
      throw Error("Installer default does not match the release tag");
  }
  return pin || EVENT === "workflow_dispatch" ? TAG : newest(tags);
}

if (import.meta.main) console.log(siteTag(JSON.parse(await Bun.stdin.text())));
