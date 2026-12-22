import { expect, test } from "bun:test";
import { type Build, z3Summary } from "./summary.ts";

const key = "a".repeat(64);
const archive = "linux/x86_64/release/" + "b".repeat(64);
const fromSource: Build = { mode: "release", status: "source", key };
const installed: Build = { mode: "release-hooks", status: "hit", key };
const render = (status: string) => z3Summary([fromSource], JSON.stringify({ status, archive }));
test("one completed outcome per profile with cache inputs folded", () => {
  const data = JSON.stringify({
    status: "mismatch",
    archive,
    inputs: { machine: "c".repeat(16), system: "d".repeat(16) },
  });
  const text = z3Summary([fromSource, fromSource], data);
  const [visible, detail] = text.split("<details>");
  expect(visible).toContain("No reviewed archive matches");
  expect(visible).not.toContain(archive);
  expect(visible).not.toContain(key);
  expect(detail).toContain(key);
  expect(detail).toContain(archive);
  expect(detail).toContain("machine ·");
  expect(text.split("Built Z3")).toHaveLength(2);
  expect(text.split(key)).toHaveLength(2);
  expect(render("unreviewed")).toContain("No reviewed archive exists");
  expect(render("checksum")).toContain("failed checksum verification");
  expect(render("verified")).toContain("did not reuse");
  expect(z3Summary([installed], data)).not.toContain("No reviewed archive");
  expect(z3Summary([], data)).not.toContain("Cache fingerprints");
});
test("hooks require a completed matching installation and discard stale restore information", () => {
  const raw = JSON.stringify({ archive, status: "failed", transfer: "HTTP 403" });
  const text = z3Summary([installed], raw, key);
  expect(text).toContain("Reused the release library for hooks");
  expect(text).not.toContain(archive);
  expect(text).not.toContain("HTTP");
  expect(z3Summary([installed], raw, "c".repeat(64))).not.toContain("Reused");
  expect(z3Summary([fromSource], raw, key)).not.toContain("Reused");
  expect(z3Summary([fromSource], raw)).toContain("HTTP 403");
  expect(() => z3Summary([{ ...installed, mode: "other" }])).toThrow();
});
test("only known field states, transfer codes and fingerprint formats reach the summary", () => {
  const poison = "\n::warning::fake\n</details>\nprivate";
  const raw = JSON.stringify({
    status: "credentials",
    fields: { R2_ACCOUNT_ID: "missing", R2_ACCESS_KEY_ID: "invalid", R2_SECRET_ACCESS_KEY: poison },
    archive,
    checksum: poison,
    inputs: { private: "b".repeat(16), cmake: poison },
  });
  const result = z3Summary([fromSource], raw);
  expect(result).toContain("`R2_ACCOUNT_ID` is missing");
  expect(result).toContain("`R2_ACCESS_KEY_ID` is invalid");
  expect(result).not.toContain("R2_SECRET_ACCESS_KEY");
  expect(result).toContain("No R2 request was sent.");
  for (const data of [
    raw,
    poison,
    "[]",
    "null",
    "x".repeat(20000),
    JSON.stringify({ status: "failed", transfer: poison, archive: archive + poison }),
  ]) {
    const text = z3Summary([{ ...fromSource, key: key + poison }], data);
    expect(text).not.toContain("::warning");
    expect(text).not.toContain("private");
    expect(text).not.toContain(key);
  }
});
