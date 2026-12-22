import { expect, test } from "bun:test";
import { classify, priorities, provider } from "./classify.ts";

test("classify uses the most demanding path independently of ordering", () => {
  const groups: Record<ReturnType<typeof classify>, string[]> = {
    text: ["CONTRIBUTING.md", "tests/README.md", "SECURITY.md", "LICENSE-APACHE"],
    docs: ["docs/learn/a-page.md", "site/content/learn/lesson/index.md", "site/components/a-figure.tsx"],
    model: ["tests/model.tal", "examples/a/model.tal", "nested/port.json"],
    tooling: [
      "src/cli/a.rs",
      "README.md",
      "examples/public/upstream/LICENSE.md",
      "tests/self/stops/NOTES.md",
      "scripts/third_party/licenses/SOURCES.md",
      "serve-ui/README.md",
      "editor/lazyvim/README.md",
      "new.md",
      "docsx/README.md",
    ],
    workflow: [".github/workflows/ci.yml", "Cargo.lock", "build.rs", ".config/nextest.toml"],
    engine: ["src/explore/search.rs", "grammar/lang", "libraries/tla", ".cargo/config.toml", "vendor/z3"],
  };
  const all = [];
  for (const kind of priorities) {
    const paths = groups[kind];
    for (const path of paths) expect(classify([path])).toBe(kind);
    all.push(...paths);
    expect(classify(all)).toBe(kind);
    expect(classify([...all].reverse())).toBe(kind);
  }
});

test("non-code READMEs, templates and mirrored docs stay out of broad engine and tooling classes", () => {
  for (const path of [
    "CITATION.cff",
    "libraries/tla/README.md",
    "libraries/tla/community/LICENSE",
    "libraries/tla/reference-5a47802/LICENSE",
    "grammar/README.md",
    "grammar/semantics.md",
    "src/backend/README.md",
    "src/parser/README.md",
    "src/serve/PROTOCOL.md",
    ".github/ISSUE_TEMPLATE/bug_report.yml",
    ".github/PULL_REQUEST_TEMPLATE.md",
    ".github/readme/talia.png",
  ])
    expect(classify([path]), path).toBe("text");

  for (const path of [
    "skills/talia/references/docs/reference/release-procedure.md",
    "skills/talia/references/docs/learn/check-in-ci-and-with-agents.md",
  ])
    expect(classify([path]), path).toBe("docs");

  for (const path of [
    "libraries/LICENSE.CommunityModules",
    "libraries/tla/standard/LICENSE",
    "skills/talia/references/patterns.md",
    "skills/talia/references/tuning.md",
    "skills/talia/references/models/network.tal",
    "skills/talia-audit/SKILL.md",
  ])
    expect(classify([path]), path).toBe("tooling");

  for (const path of [
    "libraries/bags.tal",
    "libraries/community-operators.json",
    "libraries/tla/community/BagsExt.tla",
    "libraries/tla/reference-5a47802/SHA256SUMS",
    "grammar/talia.pest",
    "src/explore/search.rs",
  ])
    expect(classify([path]), path).toBe("engine");
});

test("runner routing honors overrides and isolates VM references", () => {
  const env = {
    GITHUB_EVENT_NAME: "workflow_dispatch",
    GITHUB_REPOSITORY: "org/repo",
    VM_REPO: "org/repo",
    GITHUB_REF: "refs/heads/main",
    PROTECTED: "true",
    PRIVATE: "true",
    DEFAULT_MODE: "vm",
  };
  expect(provider({})).toBe("github");
  expect(provider(env)).toBe("vm");
  expect(
    provider({ ...env, REQUEST: "auto", DEFAULT_BRANCH: "integration", GITHUB_REF: "refs/heads/integration" }),
  ).toBe("vm");
  for (const override of [
    { PRIVATE: "false" },
    { PROTECTED: "false" },
    { VM_REPO: "" },
    { VM_REPO: "org/other" },
    { GITHUB_REF: "refs/heads/topic" },
    { GITHUB_REF: "refs/tags/v1" },
    { REQUEST: "github" },
  ]) {
    expect(provider({ ...env, ...override })).toBe("github");
  }
  expect(provider({ ...env, REQUEST: "blacksmith", PRIVATE: "false" })).toBe("blacksmith");
  expect(() => provider({ ...env, REQUEST: "unknown" })).toThrow("Invalid runner");
  expect(() => provider({ DEFAULT_MODE: "unknown" })).toThrow("Invalid runner");
});

test("PR runs require exact author and actor IDs, same repository and original actor", () => {
  const pr = {
    GITHUB_EVENT_NAME: "pull_request",
    DEFAULT_MODE: "blacksmith",
    SAME_REPOSITORY: "true",
    PR_AUTHOR_ID: "12",
    GITHUB_ACTOR_ID: "234",
    MAINTAINERS: "12,234",
    GITHUB_ACTOR: "owner",
    GITHUB_TRIGGERING_ACTOR: "owner",
  };
  for (const PRIVATE of ["true", "false"]) expect(provider({ ...pr, PRIVATE })).toBe("blacksmith");
  for (const field of [
    { PR_AUTHOR_ID: "2" },
    { GITHUB_ACTOR_ID: "23" },
    { MAINTAINERS: "" },
    { PR_AUTHOR_ID: "" },
    { GITHUB_TRIGGERING_ACTOR: "other" },
    { SAME_REPOSITORY: "false" },
    { GITHUB_EVENT_NAME: "pull_request_target" },
    { DEFAULT_MODE: "vm" },
    { DEFAULT_MODE: "github" },
  ])
    expect(provider({ ...pr, ...field })).toBe("github");
});
