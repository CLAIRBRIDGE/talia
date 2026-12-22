import type { Match } from "./matrix.ts";

export const leanPattern = /(?:^|::)tool_lean(?:_[a-z_]+)?::/;
type Lane = "release" | "hooks";
type Case = Match & { platform: string; lane: Lane };
type Focused = { version: 1; tests: Case[] };

function identity({ binary, name }: Match) {
  if (
    !["talia", "talia::it", "talia::bin/talia"].includes(binary) ||
    typeof name !== "string" ||
    !/^\w+(?:::\w+)*$/.test(name) ||
    leanPattern.test(name)
  )
    throw Error("Invalid diagnostic test identity");
  return `${binary} ${name}`;
}

function unique(keys: string[]) {
  if (new Set(keys).size !== keys.length) throw Error("Duplicate diagnostic test");
  return keys;
}

// The plan imports this module in isolation. Only plain JSON identifiers are
// accepted, so comparing compact text also catches duplicate object keys.
export function parseFocused(text: string): Focused {
  if (!text || Buffer.byteLength(text) > 65_535) throw Error("Missing or oversized focused input");
  const data = JSON.parse(text);
  if (
    data?.version !== 1 ||
    Object.keys(data).length !== 2 ||
    !Array.isArray(data.tests) ||
    data.tests.length === 0 ||
    data.tests.length > 256 ||
    JSON.stringify(data) !== text.replace(/[\t\r\n ]/g, "")
  )
    throw Error("Invalid focused input");
  const tests: Case[] = data.tests;
  unique(
    tests.map((row) => {
      if (
        !row ||
        Object.keys(row).length !== 4 ||
        !["linux-x64", "linux-arm64", "macos-arm64"].includes(row.platform) ||
        !["release", "hooks"].includes(row.lane)
      )
        throw Error("Invalid diagnostic platform or profile");
      return `${row.platform} ${row.lane} ${identity(row)}`;
    }),
  );
  return { version: 1, tests };
}

export function checkGateInputs(focus = "", filter = "") {
  if (filter === "none()") {
    if (!focus) throw Error("Missing diagnostic cases for the empty fallback filter");
  } else if (focus && filter) throw Error("Use either exact diagnostic cases or a filter");
}

export function failures(platform: string, lane: Lane, text: string): Match[] {
  const selected = parseFocused(text).tests.filter((row) => row.platform === platform);
  if (!selected.length || !["release", "hooks"].includes(lane))
    throw Error("Unselected diagnostic platform or profile");
  return selected.filter((row) => row.lane === lane).map(({ binary, name }) => ({ binary, name }));
}

export function failureFilter(tests: Match[]): string {
  if (!tests.length) throw Error("No focused tests for this profile");
  return unique(tests.map(identity))
    .sort()
    .map((pair) => {
      const [binary, name] = pair.split(" ");
      return `(binary_id(=${binary}) & test(=${name}))`;
    })
    .join(" | ");
}

export function verifyFailures(expected: Match[], actual: Match[]): void {
  const pending = new Set(unique(expected.map(identity)));
  for (const test of actual) {
    const name = identity(test);
    if (!pending.delete(name)) throw Error(`Unexpected or duplicate diagnostic match: ${name}`);
  }
  if (pending.size) throw Error(`Missing diagnostic tests: ${[...pending].join(", ")}`);
}
