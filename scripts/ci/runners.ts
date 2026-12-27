import { appendFileSync } from "node:fs";
import { checkGateInputs, parseFocused } from "../testing/gate_failures.ts";

export type Provider = "github" | "blacksmith" | "vm";
export type Environment = Readonly<Record<string, string | undefined>>;

export function isolateTests(env: Environment, mode: Provider) {
  return (
    mode !== "vm" &&
    (env.GITHUB_EVENT_NAME === "push" ||
      env.GITHUB_EVENT_NAME === "workflow_dispatch" ||
      env.GITHUB_EVENT_NAME === "pull_request")
  );
}

export function provider(env: Environment, workflow: "ci" | "gate" = "ci"): Provider {
  const mode = !env.REQUEST || env.REQUEST === "auto" ? env.DEFAULT_MODE || "github" : env.REQUEST;
  if (mode !== "github" && mode !== "blacksmith" && mode !== "vm") throw new Error("Invalid runner mode");
  if (env.GITHUB_EVENT_NAME?.startsWith("pull_request")) {
    // GitHub applies fork approval before CI starts. PRs never run on the private VM.
    return workflow === "ci" && env.GITHUB_EVENT_NAME === "pull_request" && mode === "blacksmith" ? mode : "github";
  }
  if (mode !== "vm") return mode;
  const allowed =
    env.PRIVATE === "true" &&
    env.PROTECTED === "true" &&
    env.VM_REPO &&
    env.VM_REPO === env.GITHUB_REPOSITORY &&
    (env.GITHUB_REF === "refs/heads/main" ||
      (!!env.DEFAULT_BRANCH && env.GITHUB_REF === "refs/heads/" + env.DEFAULT_BRANCH));
  return allowed ? "vm" : "github";
}

const platforms = [
  {
    platform: "linux-x64",
    hosted: "ubuntu-24.04",
    burst: "blacksmith-32vcpu-ubuntu-2404",
    shard: "blacksmith-8vcpu-ubuntu-2404",
    single: "blacksmith-4vcpu-ubuntu-2404",
    "nextest-asset": "cargo-nextest-0.9.150-x86_64-unknown-linux-gnu.tar.gz",
    "nextest-sha256": "b0959bc64232974224cf9fb22c915845398c0e8668fa7831eb5b43fb1eef781f",
  },
  {
    platform: "linux-arm64",
    hosted: "ubuntu-24.04-arm",
    burst: "blacksmith-32vcpu-ubuntu-2404-arm",
    shard: "blacksmith-8vcpu-ubuntu-2404-arm",
    single: "blacksmith-4vcpu-ubuntu-2404-arm",
    "nextest-asset": "cargo-nextest-0.9.150-aarch64-unknown-linux-gnu.tar.gz",
    "nextest-sha256": "9164568e9840c6509177086828ac7d3178c2d8feb0658b4d2bff62fa620e98c8",
  },
  {
    platform: "macos-arm64",
    hosted: "macos-15",
    burst: "blacksmith-12vcpu-macos-15",
    shard: "blacksmith-6vcpu-macos-15",
    single: "blacksmith-6vcpu-macos-15",
    "nextest-asset": "cargo-nextest-0.9.150-universal-apple-darwin.tar.gz",
    "nextest-sha256": "82a759b4d218d38359424196ab244c470e8f7c7d149c814fbbeef4d67c3c301a",
  },
] as const;

export function gateMatrix(selection: string | undefined, focus = "", filter = "") {
  const include = platforms.filter(
    ({ platform }) =>
      selection === "all" || (selection === "non-local" && platform !== "linux-x64") || platform === selection,
  );
  if (!include.length) throw Error("Expected a supported release platform");
  checkGateInputs(focus, filter);
  const cases = focus ? parseFocused(focus).tests : [];
  if (cases.some((test) => !include.some(({ platform }) => platform === test.platform)))
    throw Error("Diagnostic case outside the requested platforms");
  return {
    include: include.map((item) => {
      const selected = cases.filter((test) => test.platform === item.platform);
      if (focus && !selected.length) throw Error("Missing diagnostic cases for " + item.platform);
      return { ...item, hooks: !focus || selected.some((test) => test.lane === "hooks") };
    }),
  };
}

const platformNames = {
  "linux-x64": "Linux x64",
  "linux-arm64": "Linux ARM64",
  "macos-arm64": "macOS ARM64",
} as const;

export function platformName(platform: string) {
  return Object.hasOwn(platformNames, platform)
    ? platformNames[platform as keyof typeof platformNames]
    : "Native platform";
}

export function runnerName(mode: string | undefined, platform = "linux-x64") {
  if (mode === "blacksmith") return "Blacksmith";
  if (mode === "vm" && platform === "linux-x64") return "Private VM";
  if (mode === "github" || mode === "vm") return "GitHub";
  return "Runner unavailable";
}

export function qualificationTitle(diagnostic: boolean, filtered: boolean) {
  return "Release qualification" + (diagnostic ? " · Diagnostic tests" : filtered ? " · Filtered tests" : "");
}

export function gatePlan(env: Environment) {
  const { QUALIFY, PLATFORMS, TALIA_GATE_FAILURES, FILTER, BASE_COMMIT } = env;
  const scoped = !!BASE_COMMIT;
  if (scoped) {
    if (QUALIFY !== "true") throw Error("Scoped qualification requires qualify=true.");
    if (!/^[0-9a-f]{40}$/.test(BASE_COMMIT))
      throw Error("Scoped qualification base_commit must be a 40-hex commit SHA.");
  }
  const matrix = gateMatrix(PLATFORMS, TALIA_GATE_FAILURES, FILTER);
  if (QUALIFY === "true") {
    if (env.GITHUB_REPOSITORY !== "CLAIRBRIDGE/talia")
      throw Error("Full qualification requires CLAIRBRIDGE/talia. Use diagnostics elsewhere.");
    if (FILTER || TALIA_GATE_FAILURES || matrix.include.some((row) => row.platform === "linux-x64" || !row.hooks))
      throw Error(
        "Full qualification requires an unfiltered ARM platform. Run just qualify-release locally on Linux x64.",
      );
    if (
      env.GITHUB_EVENT_NAME !== "workflow_dispatch" ||
      env.PROTECTED !== "true" ||
      !env.GITHUB_REF?.startsWith("refs/heads/")
    )
      throw Error("Choose a protected branch for full qualification.");
  }
  if (scoped) {
    return {
      include: matrix.include.map((row) => ({ ...row, hooks: false })),
    };
  }
  return matrix;
}

export function gateOverview(
  mode: Provider,
  matrix: ReturnType<typeof gateMatrix>,
  focus = "",
  filter = "",
  qualify = false,
) {
  const selected = focus ? parseFocused(focus).tests : [];
  const title = qualificationTitle(!!focus, !!filter);
  const lines = ["## Planned · " + title, ""];
  if (focus) {
    lines.push("**" + selected.length + (selected.length === 1 ? " selected test" : " selected tests") + "**", "");
  } else
    lines.push(
      qualify
        ? "Full ARM qualification runs release and hook tests including Lean, plus supplemental conformance."
        : filter
          ? "The filter applies to release and hooks."
          : "Release and hooks will run on each selected platform. Lean runs separately in CI.",
      "",
    );
  lines.push("| Platform | Runner | Release | Hooks |", "| --- | --- | ---: | ---: |");
  for (const { platform } of matrix.include) {
    const column = (lane: string) =>
      focus
        ? String(selected.filter((t) => t.platform === platform && t.lane === lane).length || "Skipped")
        : filter
          ? "Filtered"
          : "All";
    lines.push(
      ["", platformName(platform), runnerName(mode, platform), column("release"), column("hooks"), ""]
        .join(" | ")
        .trim(),
    );
  }
  lines.push(
    "",
    qualify
      ? "Each platform records its evidence after all required jobs pass."
      : "Partial coverage. This run cannot provide release evidence.",
  );
  return lines.join("\n") + "\n";
}

if (import.meta.main) {
  const env = process.env;
  if (!env.GITHUB_OUTPUT) throw Error("Missing GITHUB_OUTPUT");
  const matrix = gatePlan(env);
  const mode = provider(env, "gate");
  appendFileSync(env.GITHUB_OUTPUT, "mode=" + mode + "\nmatrix=" + JSON.stringify(matrix) + "\n");
  if (env.GITHUB_STEP_SUMMARY)
    appendFileSync(
      env.GITHUB_STEP_SUMMARY,
      gateOverview(mode, matrix, env.TALIA_GATE_FAILURES, env.FILTER, env.QUALIFY === "true"),
    );
}
