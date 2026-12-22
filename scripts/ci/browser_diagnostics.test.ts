import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readdirSync, rmSync, symlinkSync, truncateSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { collect } from "./browser_diagnostics.ts";

test("failure artifacts only contain bounded traces and screenshots from this run", () => {
  const temp = mkdtempSync(join(tmpdir(), "talia-diagnostics-"));
  try {
    const root = join(temp, "results");
    expect(collect(root, temp)).toBeUndefined();
    const failed = join(root, "claims");
    mkdirSync(failed, { recursive: true });
    writeFileSync(join(temp, "outside"), "private");
    symlinkSync(join(temp, "outside"), join(failed, "test-failed-2.png"));
    symlinkSync(temp, join(root, "loop"));
    writeFileSync(join(failed, "other.txt"), "private");
    const big = join(failed, "test-failed-3.png");
    writeFileSync(big, "");
    truncateSync(big, 32 * 1024 * 1024 + 1);
    expect(collect(root, temp)).toBeUndefined();
    writeFileSync(join(failed, "trace.zip"), "trace");
    writeFileSync(join(failed, "test-failed-1.png"), "image");
    const dir = collect(root, temp);
    if (!dir) throw Error("Expected diagnostics");
    expect(
      readdirSync(dir)
        .map((name) => name.slice(2))
        .sort(),
    ).toEqual(["claims-test-failed-1.png", "claims-trace.zip"]);
    for (let i = 4; i < 15; i++) writeFileSync(join(failed, "test-failed-" + i + ".png"), "image");
    const full = collect(root, temp);
    if (!full) throw Error("Expected diagnostics");
    expect(readdirSync(full)).toHaveLength(10);
  } finally {
    rmSync(temp, { recursive: true, force: true });
  }
});
