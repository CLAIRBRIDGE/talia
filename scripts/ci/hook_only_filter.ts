#!/usr/bin/env bun
import { readFileSync } from "node:fs";

export type Listing = {
  "rust-suites": Record<string, { testcases?: Record<string, unknown> }>;
};

export function hookOnlyFilter(defaultListing: Listing, featuredListing: Listing) {
  const defaults = defaultListing["rust-suites"];
  const featured = featuredListing["rust-suites"];
  const filters = [];
  for (const binary of Object.keys(featured).sort()) {
    const previous = defaults[binary]?.testcases ?? {};
    const added = Object.keys(featured[binary].testcases ?? {})
      .filter((name) => !Object.hasOwn(previous, name))
      .sort();
    if (!added.length) continue;
    for (const word of [binary, ...added]) {
      if (/[()| \t\n]/.test(word)) throw new Error(`cannot name '${word}' in a nextest filter`);
    }
    const cases = added.map((name) => `test(=${name})`).join(" | ");
    filters.push(`(binary_id(=${binary}) & (${cases}))`);
  }
  return filters.join(" | ") || "none()";
}

if (import.meta.main) {
  const files = Bun.argv.slice(2);
  if (files.length !== 2) {
    console.error("hook_only_filter.ts DEFAULT.json FEATURED.json");
    process.exit(2);
  }
  try {
    const read = (path: string): Listing => JSON.parse(readFileSync(path, "utf8"));
    console.log(hookOnlyFilter(read(files[0]), read(files[1])));
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
