#!/usr/bin/env bun
const tagPattern = /^v\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$/;

export function newest(tags: Iterable<string>) {
  let best: string | undefined;
  for (const tag of tags) {
    if (tagPattern.test(tag) && (!best || Bun.semver.order(tag.slice(1), best.slice(1)) > 0)) best = tag;
  }
  return best;
}

if (import.meta.main) {
  const tag = newest((await Bun.stdin.text()).split(/\r?\n/).map((line) => line.trim()));
  if (!tag) {
    console.error("no release tag on standard input");
    process.exit(1);
  }
  console.log(tag);
}
