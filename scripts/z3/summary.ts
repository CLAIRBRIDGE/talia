export type Build = { mode: string; status: "source" | "hit"; key?: string };
type Fields = Record<string, unknown>;

function fields(value: unknown): Fields {
  return typeof value === "object" && value && !Array.isArray(value) ? (value as Fields) : {};
}

function lookup(raw: string | undefined) {
  try {
    return raw && raw.length < 16384 ? fields(JSON.parse(raw)) : {};
  } catch {
    return {};
  }
}

function reason(info: Fields) {
  switch (info.status) {
    case "credentials": {
      const invalid = fields(info.fields);
      const labels = ["R2_ACCOUNT_ID", "R2_ACCESS_KEY_ID", "R2_SECRET_ACCESS_KEY"];
      const problems = labels
        .filter((k) => invalid[k] === "missing" || invalid[k] === "invalid")
        .map((k) => `\`${k}\` is ${invalid[k]}.`);
      if (!problems.length) problems.push("R2 credentials were missing or invalid.");
      return ["Check the Z3 read settings.", ...problems, "No R2 request was sent."].join(" ");
    }
    case "verified":
      return "CMake did not reuse the verified download. Check the build log for the configuration difference.";
    case "mismatch":
      return "No reviewed archive matches this build. Compare the input fingerprints before updating the pin.";
    case "unreviewed":
      return "No reviewed archive exists for this platform and profile.";
    case "checksum":
      return "The archive failed checksum verification. Check the reviewed pin and archive.";
    case "failed": {
      const code =
        typeof info.transfer === "string" && /^(HTTP [1-5][0-9]{2}|curl [0-9]{1,3})$/.test(info.transfer)
          ? ` (${info.transfer})`
          : "";
      return `The cache lookup failed${code}. Check the restore log.`;
    }
    default:
      return "";
  }
}

export function z3Summary(builds: Build[], raw?: string, handoff?: string) {
  const info = handoff ? {} : lookup(raw);
  const lines = ["### Z3", ""];
  if (!builds.length) return [...lines, "No completed Z3 installation found. No cache hit recorded."].join("\n");
  const source = new Set<string>(),
    hits = new Set<string>(),
    detail = new Set<string>();
  let reused = false;
  for (const { mode, status, key } of builds) {
    if (!["release", "release-hooks", "test-fast", "ci-release", "debug"].includes(mode))
      throw Error("Unknown Z3 profile");
    if (key && /^[a-f0-9]{64}$/.test(key)) {
      detail.add(`CMake (${mode}) · \`${key}\``);
      if (status === "hit" && mode === "release-hooks" && key === handoff) {
        reused = true;
        continue;
      }
    }
    if (status === "source") source.add(mode);
    else hits.add(mode);
  }
  if (source.size) lines.push(`**Built Z3 from source for ${[...source].join(", ")}.** ${reason(info)}`.trimEnd(), "");
  if (reused) lines.push("**Reused the release library for hooks.** CMake verified the library from this run.", "");
  if (hits.size) {
    const origin =
      info.origin === "actions"
        ? " from the verified Actions cache ZIP"
        : info.status === "verified"
          ? " from private R2"
          : "";
    lines.push(`**CMake installed the prebuilt library for ${[...hits].join(", ")}${origin}.**`, "");
  }
  if (
    typeof info.archive === "string" &&
    /^(linux|darwin)\/(x86_64|arm64|aarch64)\/(release|debug)\/[0-9a-f]{64}$/.test(info.archive)
  ) {
    detail.add(`Archive · \`${info.archive}\``);
    if (typeof info.checksum === "string" && /^[a-f0-9]{64}$/.test(info.checksum))
      detail.add(`Verified SHA-256 · \`${info.checksum}\``);
    for (const [label, value] of Object.entries(fields(info.inputs))) {
      if (
        /^(z3|z3-build\/CMakeLists\.txt|machine|system|generator|cmake|libc|sdk|deployment|(-D)?CMAKE_C(XX)?_COMPILER)$/.test(
          label,
        ) &&
        typeof value === "string" &&
        /^[a-f0-9]{16}$/.test(value)
      )
        detail.add(`${label} · \`${value}\``);
    }
  }
  if (detail.size)
    lines.push(
      "<details>",
      "<summary>Cache fingerprints</summary>",
      "",
      ...[...detail].map((entry) => "- " + entry),
      "",
      "</details>",
    );
  return lines.join("\n").trimEnd();
}
