import { closeSync, mkdirSync, openSync, readdirSync, readFileSync, readSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { unzipSync, type Zippable, zipSync } from "fflate";
import { create, extract } from "tar";

export function sha256(path: string) {
  const hash = new Bun.CryptoHasher("sha256");
  const buffer = Buffer.alloc(1024 * 1024);
  const fd = openSync(path, "r");
  try {
    for (;;) {
      const count = readSync(fd, buffer);
      if (!count) return hash.digest("hex");
      hash.update(buffer.subarray(0, count));
    }
  } finally {
    closeSync(fd);
  }
}

export function safeDestination(root: string, member: string) {
  const name = member.replace(/\/$/, "");
  if (/[\\:\0]/.test(name) || name.split("/").some((part) => !part || part === "." || part === ".."))
    throw new Error("unsafe archive path: " + member);
  return resolve(root, name);
}

export async function createTar(archive: string, staging: string, rootName: string) {
  safeDestination(staging, rootName);
  await create(
    {
      file: archive,
      cwd: staging,
      gzip: true,
      portable: true,
      prefix: rootName,
    },
    readdirSync(staging).sort(),
  );
}

export async function createZip(archive: string, staging: string, rootName: string, executables: Set<string>) {
  safeDestination(staging, rootName);
  const entries: Zippable = {};
  const paths = new Bun.Glob("**/*").scanSync({
    cwd: staging,
    onlyFiles: true,
    dot: true,
  });
  for (const path of Array.from(paths).sort()) {
    const relative = path.replaceAll("\\", "/");
    const mode = executables.has(relative) ? 0o100755 : 0o100644;
    entries[rootName + "/" + relative] = [readFileSync(join(staging, path)), { os: 3, attrs: mode << 16 }];
  }
  writeFileSync(archive, zipSync(entries, { level: 9 }));
}

export async function unpack(archive: string, destination: string) {
  if (readdirSync(destination).length) throw new Error("unpack requires an empty directory");
  if (archive.endsWith(".tar.gz")) {
    await extract({
      file: archive,
      cwd: destination,
      strict: true,
      keep: true,
      filter(path, entry) {
        safeDestination(destination, path);
        if (entry.type !== "File" && entry.type !== "Directory") throw new Error("unsafe tar entry: " + path);
        return true;
      },
    });
    return;
  }
  if (!archive.endsWith(".zip")) throw new Error("unsupported archive: " + archive);
  for (const [name, data] of Object.entries(unzipSync(readFileSync(archive)))) {
    const path = safeDestination(destination, name);
    if (name.endsWith("/")) mkdirSync(path, { recursive: true });
    else {
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, data, { flag: "wx" });
    }
  }
}
