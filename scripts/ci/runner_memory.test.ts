import { expect, test } from "bun:test";
import { linuxAvailableBytes } from "./runner_memory.ts";

const host = {
  "/proc/meminfo": "MemFree:    20 kB\nMemAvailable:    10240 kB\n",
  "/proc/self/cgroup": "0::/pool/job",
};
const MiB = 2 ** 20;
const sample = (files: Record<string, string>) => linuxAvailableBytes((path) => files[path] ?? "");

test("Linux counts reclaimable host memory and respects the smallest cgroup v2 headroom", () => {
  expect(sample(host)).toBe(10 * MiB);
  const group = {
    ...host,
    "/sys/fs/cgroup/pool/job/memory.max": String(20 * MiB),
    "/sys/fs/cgroup/pool/job/memory.current": String(12 * MiB),
    "/sys/fs/cgroup/pool/memory.max": String(40 * MiB),
    "/sys/fs/cgroup/pool/memory.current": String(37 * MiB),
  };
  expect(sample(group)).toBe(3 * MiB);
  expect(sample({ ...group, "/sys/fs/cgroup/pool/memory.max": "max" })).toBe(8 * MiB);
  expect(sample({ ...group, "/sys/fs/cgroup/pool/job/memory.current": String(21 * MiB) })).toBe(0);
  expect(sample({ ...group, "/proc/meminfo": "MemAvailable: 1024 kB" })).toBe(MiB);
});

test("a missing or malformed reading is never interpreted as free memory", () => {
  expect(sample({})).toBeNull();
  expect(sample({ "/proc/meminfo": "MemFree: 40 kB" })).toBeNull();
  expect(sample({ ...host, "/sys/fs/cgroup/pool/job/memory.max": "1024" })).toBe(10 * MiB);
  expect(
    sample({ ...host, "/sys/fs/cgroup/pool/job/memory.max": "1000", "/sys/fs/cgroup/pool/job/memory.current": "bad" }),
  ).toBe(10 * MiB);
  expect(
    sample({
      "/proc/self/cgroup": "0::/",
      "/sys/fs/cgroup/memory.max": "4096",
      "/sys/fs/cgroup/memory.current": "1024",
    }),
  ).toBe(3072);
});
