export const READER_EXCEPTIONS: Record<string, string> = {
  "tests/python/test_backend_faults.py::vendor":
    "The test creates a temporary vendor folder to verify symlink staging.",
  "scripts/conformance/check_conformance.py::scripts":
    "The conformance runner hashes sources or constructs command names.",
  "scripts/conformance/check_conformance.py::tests":
    "The conformance runner hashes sources or sets unittest's discovery root.",
  "scripts/conformance/check_conformance.py::proofs":
    "The conformance runner hashes selected source extensions, not proof documentation.",
  "scripts/conformance/check_conformance.py::examples":
    "The separate conformance command hashes sources for its receipt.",
  "scripts/conformance/check_conformance.py::.gitattributes":
    "The separate conformance command hashes file attributes for its receipt.",
  "scripts/conformance/check_conformance.py::scripts/build/build_compiler.py":
    "The release conformance command runs the build; its Python test only probes commands with options.",
  "scripts/conformance/check_conformance.py::experiments/emitter/Cargo.toml":
    "The Python profile test skips Cargo commands.",
  "scripts/lean/check_lean.py::proofs":
    "The standalone Lean gate builds named proof modules and does not test the README.",
  "scripts/lean/check_lean_conformance.py::proofs":
    "The standalone Lean gate builds named proof modules and does not test the README.",
  "scripts/lean/check_lean_search.py::proofs":
    "The checker builds named Talia proof modules, not the README or emitter proof inputs.",
  "scripts/conformance/check_public_baselines.py::examples/public/reference":
    "The separate baseline check passes named model and configuration files to TLC.",
  "scripts/tlc/check_tla_recursion.py::tests":
    "The checker constructs narrower input paths; other files under tests are not inputs.",
  "scripts/tlc/check_tla_recursion.py::examples":
    "The checker constructs narrower port paths; other example files are not inputs.",
  "scripts/tlc/check_tla_rules.py::tests": "The checker joins this component with tla-rules, which has its own rule.",
  "scripts/conformance/differential_support.py::examples/public/drafts/simple.tal":
    "The differential tests supply a temporary model at this relative path.",
  "scripts/conformance/differential_support.py::examples/public/drafts/simple-execution.tal":
    "The differential tests use this name for entries or temporary files.",
  "scripts/conformance/differential_support.py::examples/public/drafts/simple-fair.tal":
    "The differential tests check this entry name, not the repository file's bytes.",
  "tests/python/test_conformance_profiles.py::tests/python": "The assertion checks the command arguments only.",
  "scripts/conformance/check_conformance.py::tests/python":
    "The profile test checks the discovery command without running it.",
  "tests/python/test_z3_cmake.py::vendor/z3": "The test makes this folder under a temporary folder.",
  "tests/python/test_z3_cmake.py::vendor/z3-build": "The test makes this folder under a temporary folder.",
  "tests/python/test_z3_cmake.py::vendor/z3-build/CMakeLists.txt":
    "The test writes this file under a temporary folder.",
  "tests/python/test_z3_cmake.py::z3-build/CMakeLists.txt":
    "The string is a line of the key, not a path that the test reads.",
  "scripts/conformance/validate_native_differential.py::examples/public/drafts/approvals.tal":
    "The test checks that the path appears in a list of entries, not the example's contents.",
  "scripts/conformance/validate_native_differential.py::examples/public/drafts/handshake.tal":
    "The test checks that the path appears in a list of entries, not the example's contents.",
  "src/mcp/mod.rs::tools": "The literal names an MCP request field.",
  "src/mcp/tests.rs::tools": "The literal names an MCP response field.",
  "tests/it/cli/agent_skill.rs::tools": "The literal names an MCP response field.",
  "src/mcp/open_tests.rs::tools": "The literal names an MCP response field.",
  "src/trace.rs::src/lsp/json.rs": "Rust compiles this module only without native; the literal is not a test input.",
  "src/trace/apalache_output.rs::Foo/E_Foo.tal":
    "The test supplies the file in memory; it does not open the archived model.",
  "tests/it/backend_tla/ports/tool_tlc.rs::examples/public/ports":
    "The walker selects port.json and manifest sources, not every sibling file.",
  "tests/it/certificate/certify.rs::editor": "The test creates a stub checker named editor.",
  "tests/it/check/meaning_faults.rs::tests/fixtures":
    "The helper joins this directory with specific model paths audited separately.",
  "tests/it/check/report_graph.rs::notes": "The literal names a model variable.",
  "tests/it/cli/result_logic.rs::tests/self/result_logic/repros":
    "The helper joins this directory with named models; the non-model file is not read.",
  "tests/it/format.rs::tests/generated/corpus": "The formatter explicitly skips this directory.",
  "tests/it/mcp.rs::tools": "The literal names an MCP response field.",
  "tests/it/modules/correctness.rs::examples/public/ports":
    "The helper opens specific port entries, not every sibling file.",
  "tests/it/modules/correctness.rs::examples/public/ports/MisraReachability":
    "The test opens the port manifest and models, not the port notes.",
  "tests/it/modules/modules_cli.rs::.gitignore": "The test checks a new project's generated ignore file.",
  "tests/it/modules/refinement_jobs.rs::tests/self/refinement/repros":
    "The helper reads named models, not notes or runner files.",
  "tests/it/native/edge_at_once_model.rs::design": "The literal labels a generated model.",
  "tests/it/native/edge_by_fingerprint_model.rs::design": "The literal labels a generated model.",
  "tests/it/native/edge_target_model.rs::design": "The literal labels a generated model.",
  "tests/it/native/renumber_model.rs::design": "The literal labels a generated model.",
  "tests/python/test_install.py::LICENSE-MIT": "The test creates or checks a packaged fixture license.",
  "src/serve/refinement_sweep_tests.rs::tests/fixtures":
    "The sweep reads each model with a refines clause in the folder; a change of the view's code selects it through src/serve/* and src/explore/*, and each model's own unit checks its verdict.",
  "src/serve/refinement_sweep_tests.rs::examples":
    "The sweep reads each model with a refines clause in the folder; a change of the view's code selects it through src/serve/* and src/explore/*, and each model's own unit checks its verdict.",
  "src/serve/graph_sweep_tests.rs::tests/fixtures":
    "The sweep reads each model with a spec in the folder; a change of the route or of the trace ids selects it through src/serve/* and src/explore/*.",
  "src/serve/graph_sweep_tests.rs::examples":
    "The sweep reads each model with a spec in the folder; a change of the route or of the trace ids selects it through src/serve/* and src/explore/*.",
  "src/serve/refinement_sweep_tests.rs::examples/public/ports/ewd998/ewd998_pcal.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::examples/public/ports/ewd998/mc_ewd998.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::examples/public/ports/ewd998/mc_ewd998_chan.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::examples/public/ports/ewd998/mc_smoke_ewd998.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::tests/fixtures/meaning/mapped_range/model.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::tests/fixtures/meaning/mapped_range_key/model.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::tests/fixtures/meaning/mapped_range_map/model.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "src/serve/refinement_sweep_tests.rs::tests/fixtures/symbolic/map_equality_estimate/s290/main.tal":
    "The sweep's list of known uncovered clauses names this model; the sweep reads it through its folder walk.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_max_boundary.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_multiply_overflow.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/drafts/approvals.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_big_literal.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/deadlock.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/drafts/simple-execution.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/drafts/handshake.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_big_scenario_parameter.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_i64_overflow.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/ports/MissionariesAndCannibals/model.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::tests/fixtures/contracts/integer_add_overflow.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/ports/locks_auxiliary_vars/peterson_core.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/drafts/simple-fair.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
  "tests/python/test_native_differential.py::examples/public/drafts/simple.tal":
    "The assertion checks which path names the input manifests produce, not this file's contents.",
};

export const READER_SCOPES: Record<string, string[]> = {
  "src/modules/cost_tests.rs::examples": ["*.tal"],
  "src/modules/cost_tests.rs::tests/fixtures": ["*.tal"],
  "src/modules/cost_tests.rs::tests/compiler/fixtures": ["*.tal"],
  "src/modules/load_cache.rs::tests/fixtures/refinement": ["*.tal"],
  "src/modules/load_cache_tests.rs::examples": ["*.tal"],
  "src/modules/load_cache_tests.rs::tests/fixtures": ["*.tal"],
  "src/modules/load_cache_tests.rs::tests/compiler/fixtures": ["*.tal"],
  "src/trace/tests/delta_corpus.rs::examples/public/ports": ["*.tal"],
  "src/trace/tests/delta_corpus.rs::tests/fixtures": ["*.tal"],
  "tests/generated/fuzz.rs::tests": ["*.tal"],
  "tests/generated/fuzz.rs::examples": ["*.tal"],
  "tests/generated/fuzz.rs::libraries": ["*.tal"],
  "tests/it/apalache/apalache/tool_apalache.rs::tests/compiler/fixtures/valid": ["*.tal"],
  "tests/it/backend_tla/observe.rs::examples/public/ports": ["*.tal"],
  "tests/it/backend_tla/observe.rs::tests/fixtures": ["*.tal"],
  "tests/it/certificate/reference/tool_lean.rs::tests": ["*.tal"],
  "tests/it/certificate/reference/tool_lean.rs::examples": ["*.tal"],
  "scripts/conformance/check_conformance.py::src": [
    "*.rs",
    "*.isle",
    "*.pest",
    "*.py",
    "*.ts",
    "*.json",
    "*.tal",
    "*.tla",
    "*.cfg",
    "*.lean",
    "*.toml",
  ],
  "scripts/conformance/check_conformance.py::grammar": ["*.pest"],
  "scripts/lean/check_lean_conformance.py::src": ["*.rs"],
  "tests/it/cli/agent_skill.rs::skills/talia": ["skills/talia/SKILL.md", "skills/talia/models/*"],
  "tests/it/cli/agent_skill.rs::skills/talia/references": [
    "skills/talia/references/patterns.md",
    "skills/talia/references/tuning.md",
    "skills/talia/references/models/*",
  ],
  "tests/it/cli/switches_same/corpus.rs::tests/fixtures": ["*.tal"],
  "tests/it/cli/switches_same/corpus.rs::tests/self": ["*.tal"],
  "tests/it/cli/switches_same/corpus.rs::examples/public/ports": ["*/model.tal"],
  "tests/it/modules/modules.rs::tests/fixtures/refinement": ["*.tal"],
  "tests/it/modules/modules.rs::tests/generated/corpus/rewrite_forms_agree": ["*.tal"],
  "tests/it/modules/modules.rs::tests/generated/corpus/rewrite_repository_models": ["*.tal"],
  "tests/it/modules/modules_snapshot.rs::examples": ["*.tal"],
  "tests/it/modules/modules_snapshot.rs::tests/fixtures": ["*.tal"],
  "tests/it/modules/modules_snapshot.rs::tests/compiler/fixtures": ["*.tal"],
  "tests/it/parser/parser.rs::tests/compiler/fixtures/valid": ["*.tal"],
  "tests/it/process/ports.rs::examples/public/ports": ["*.tal"],
  "tests/support/mod.rs::docs": ["*.md", "*.mdx"],
  "tests/support/mod.rs::skills": ["*.md"],
  "tests/python/test_jugs_graph.py::tests/fixtures/graphs": ["*.dot"],
  "scripts/conformance/validate_native_differential.py::examples": ["*/port.json"],
};

export const SHARED_RUST_READERS: Record<string, string[]> = {
  "tests/it/main.rs::tests/generated/main.rs": ["generated"],
  "tests/support/mod.rs::docs": ["docs", "format"],
  "tests/support/mod.rs::README.md": ["docs", "format"],
  "tests/it/apalache/apalache/tool_apalache.rs::docs/learn/tutorial.md": ["tutorial_models"],
  "tests/it/certificate/certify/tool_lean/tutorial.rs::docs/learn/tutorial.md": ["tutorial_models"],
  "tests/it/native/liveness.rs::docs/learn/tutorial.md": ["tutorial_models"],
  "tests/it/symbolic/symbolic_liveness.rs::docs/learn/tutorial.md": ["tutorial_models"],
  "tests/support/mod.rs::skills": ["docs", "format"],
  "tests/support/mod.rs::docs/reference/cli.md": ["docs", "format"],
  "tests/support/mod.rs::docs/reference/grammar.md": ["docs", "format"],
  "tests/support/mod.rs::docs/reference/language.md": ["docs", "format"],
  "tests/support/mod.rs::examples/public/drafts/simple.tal": ["backend_tla", "check"],
  "tests/support/mod.rs::examples/public/drafts/simple-execution.tal": ["backend_tla", "check"],
};

export const NAMED_READERS: Record<string, string> = {
  "tests/it/view/layout_*.rs": "view_layout",
  "tests/it/certificate/reference/tool_lean/layout.rs": "view_layout",
};

export const READER_ROOTS: Record<string, string> = {
  "tests/it/modules/correctness.rs": "examples/public/ports",
};

export const SAMPLE_PATHS = {
  ".config/nextest.toml": "all ci_scripts",
  "src/lib.rs": "all ci_scripts",
  "src/main.rs": "cli ci_scripts native_storage",
  "tests/it/main.rs": "all ci_scripts",
  "src/symbolic/engine.rs":
    "symbolic symbolic_seeds backend_tla:tool_z3 check:tool_z3 cli:tool_z3 modules:tool_z3 native:tool_z3 parser:tool_z3 ci_scripts",
  "src/explore/expansion_batch.rs": "native certificate ci_scripts native_storage",
  "src/backend/print/module.rs": "backend_tla native symbolic apalache modules ci_scripts",
  "src/backend/bounded_cases.rs": "apalache backend_tla check symbolic ci_scripts",
  "src/tla_input/mod.rs": "tla_input cli ci_scripts native_storage",
  "src/memory/arena.rs": "native certificate cli cli:tool_z3 ci_scripts native_storage",
  "src/graph_file/tests.rs": "view cli native ci_scripts native_storage",
  "src/mcp/tests.rs": "mcp ci_scripts",
  "tests/fixtures/formatter/pick.tal": "certificate format lsp generated backend_tla cli modules trace native_storage",
  "tests/fixtures/tla-input/model.tla": "cli format tla_input native_storage",
  "tests/fixtures/bounded_unreached/unreached.tal":
    "backend_tla certificate check format generated cli modules trace native_storage",
  "tests/fixtures/refinement/map_reads/control.tal":
    "apalache certificate format generated backend_tla cli modules trace native_storage",
  "tests/fixtures/card-tuples.tal":
    "certificate format view generated backend_tla cli modules trace symbolic_seeds native_storage",
  "tests/fixtures/graphs/jugs-reference.dot": "python:test_jugs_graph",
  "serve-ui/src/fixtures/grid-cases.json": "serve serve_ui",
  "serve-ui/src/grid.ts": "serve_ui site_check",
  "src/serve/ui.html": "serve serve_ui",
  "skills/talia/SKILL.md": "cli docs format",
  "CHANGELOG.md": "ci_scripts",
  "tests/it/parser/grammar.rs": "parser ci_scripts",
  "tests/it/tla_input/tool_tlc/corpus.rs": "tla_input ci_scripts",
  "tests/tlc-regression/general/test43/model.tal":
    "backend_tla certificate format native python:test_runner generated native_storage",
  "examples/public/drafts/simple.tal":
    "apalache backend_tla certificate check cli format mcp native serve site_check symbolic trace view generated modules native_storage",
  "examples/public/ports/DieHard/model.tal":
    "backend_tla certificate cli format modules native process trace view generated serve_ui python:test_native_differential native_storage",
  "editor/textmate/talia.tmLanguage.json": "parser site_check",
  "docs/development/contributing.md": "docs format site_check",
  "docs/reference/language.md": "docs format parser site_check",
  "docs/learn/tutorial.md": "docs format site_check tutorial_models",
  "Cargo.lock": "all symbolic_seeds",
};

export const RUST_SAMPLE =
  '\n            mod helper {\n                pub fn available() -> bool { talia::trace::discover().is_ok() }\n            }\n            mod area {\n                use super::helper::{available as has_tlc};\n                fn setup() { LOCK.get_or_init(has_tlc); }\n                fn fake() { command.env("TALIA_Z3", &program); }\n                #[test]\n                fn mixed() {\n                    setup();\n                    talia::trace::discover_apalache();\n                    let s = r#"talia::symbolic::solver::discover();"#;\n                }\n                #[test]\n                fn no_tools() {\n                    /* talia::trace::discover(); /* nested comment */ */\n                    skip_without("Z3", true, "fake");\n                    command.env("OTHER", "TALIA_Z3");\n                }\n                #[test]\n                fn fake_solver() { fake(); }\n            }\n            ';

export const TOOL_CASES: Record<string, [string, string, string[]]> = {
  "vendor/z3": [
    "z3",
    "modules::refinement_jobs::fair_patterns::tool_tlc::",
    [
      "an_index_named_like_an_abstract_parameter_keeps_the_verdicts",
      "indexed_tuple_pattern_fair_values_agree_on_native_tlc_and_z3",
    ],
  ],
  "src/trace/apalache.rs": [
    "apalache",
    "cli::stops::leftovers::tool_apalache::",
    ["an_apalache_run_leaves_nothing_in_the_temporary_folder"],
  ],
  "src/tla_input/judge_tlc.rs": ["tlc", "tla_input::corpus::tool_tlc::", ["tool_tlc_census_models_agree_with_tlc"]],
};
