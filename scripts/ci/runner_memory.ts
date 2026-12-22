import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";

function read(path: string) {
  try {
    return readFileSync(path, "utf8").trim();
  } catch {
    return "";
  }
}

export function linuxAvailableBytes(load = read) {
  const limits = [];
  const host = load("/proc/meminfo").match(/^MemAvailable:\s*(\d+)\s+kB$/m);
  if (host) limits.push(Number(host[1]) * 1024);
  const group = load("/proc/self/cgroup").match(/^0::(\/.*)$/m)?.[1];
  const root = "/sys/fs/cgroup";
  if (group && !group.split("/").includes("..")) {
    for (let dir = join(root, group); dir === root || dir.startsWith(`${root}/`); dir = dirname(dir)) {
      const max = load(join(dir, "memory.max"));
      if (!/^\d+$/.test(max)) continue;
      const current = load(join(dir, "memory.current"));
      if (/^\d+$/.test(current)) limits.push(Math.max(0, Number(max) - Number(current)));
    }
  }
  const readings = limits.filter(Number.isFinite);
  return readings.length ? Math.min(...readings) : null;
}
