local config = assert(arg[1], "Pass the staged Neovim config directory")
local project = assert(arg[2], "Pass the Talia workspace directory")
local output = assert(arg[3], "Pass an existing output directory")

local user_config = vim.fn.stdpath("config")
vim.opt.runtimepath:remove(user_config)
vim.opt.runtimepath:remove(user_config .. "/after")
vim.opt.runtimepath:prepend(config)
vim.opt.runtimepath:append(config .. "/after")
vim.cmd("filetype plugin on")
vim.cmd("syntax enable")

local checks = 0
local function open(path)
  vim.cmd.edit(vim.fn.fnameescape(path))
end

local function check(line_text, token, expected, offset)
  for row, line in ipairs(vim.api.nvim_buf_get_lines(0, 0, -1, false)) do
    if line:gsub("[ \t]+", " "):find(line_text:gsub("[ \t]+", " "), 1, true) then
      local col = assert(line:find(token, 1, true), token) + (offset or 0)
      local group = vim.fn.synIDattr(vim.fn.synID(row, col, 1), "name")
      assert(group == expected, string.format("%s:%d: %s expected %s, got %s", vim.fn.expand("%:t"), row, token, expected, group))
      checks = checks + 1
      return
    end
  end
  error("Missing fixture line: " .. line_text)
end

open(project .. "/examples/public/drafts/simple.tal")
assert(vim.bo.filetype == "talia")
assert(vim.b.current_syntax == "talia")
assert(vim.bo.commentstring == "# %s")
assert(vim.bo.shiftwidth == 2)
assert(vim.bo.suffixesadd == ".tal")
check("param worker_count", "param", "taliaParamKeyword")
check("state published", "state", "taliaStateKeyword")
check("state published", "published", "taliaStateName")
check("state published[workers]", "[", "taliaDomain")
check("const workers = 0..worker_count", "..", "taliaRange")
check("published |-> False", "|->", "taliaMapFill")
check("action publish_flag", "action", "taliaActionKeyword")
check("action publish_flag", "publish_flag", "taliaActionName")
check("require phase[id]", "require", "taliaGuard")
check("next {", "next", "taliaTransition")
check("published'[id] = True", "'", "taliaPrime")
check("choose id in workers", "choose", "taliaChoice")
check("choose id in workers", "in", "taliaChoice")
check("invariant completion_has_a_witness", "invariant", "taliaPropertyKeyword")
check("temporal everyone_eventually_finishes", "temporal", "taliaPropertyKeyword")
check("eventually {", "eventually", "taliaTemporal")
check("Publish -> True", "->", "taliaArrow")
check("all id in workers", "all", "taliaQuantifier")

local fixture = output .. "/current-syntax.tal"
vim.fn.writefile({
  '# action always as assert assume case choose check const constraint derived decreases enabled env eventually fair False fn for if in init inst invariant let maps else next notin param pub reach refines require requires scenario spec state step symmetric temporal True type unreachable update use view when allow expect on run pick strong process tracks start all any <=> => || && ?? == != <= >= < > + - * // % ^ ! ? = | |-> -> union intersect subseteq',
  'type Mode { Ready }',
  'param count: Int',
  'state value: Int',
  'state optional: Int?',
  'derived positive = value > 0',
  'const values = {1, 2}',
  'const filtered = {item in values | item > 1}',
  'const mapped = {item in values |-> item + 1}',
  'const image = {item + 1 for item in values}',
  'const words = (values union {3}) intersect ({1, 2, 3} - {})',
  'const arithmetic = int.abs(-8) // 2 ^ 2',
  'const subset = values subseteq words',
  'const absent = 4 notin values',
  'const fallback = None ?? 1',
  'const transformed = option.map(Some(1), fn(value) { value + 1 })',
  'const leader = pick {item in values | item > 1}',
  'invariant available { enabled step }',
  'init { value = 0 }',
  'fn ready(value: Int) -> Bool',
  '  requires value >= 0',
  '  decreases value',
  '{ True }',
  "update reset() { value' = 0 }",
  'env action tick {',
  '  assert value_nonnegative { value >= 0 }',
  "  when value == 0 { next { value' = if ready() { 1 } else { 0 } } } else { next {} }",
  '}',
  'step { choose { tick action { require ready() next {} } } }',
  'assume configured { True }',
  'invariant safe { value >= 0 && value <= count }',
  'invariant bounded { value <= count || unreachable("value above count") }',
  'reach positive { value > 0 }',
  'temporal forever { always { eventually { ready() } } }',
  'spec main {',
  '  symmetric values',
  '  fair tick on (value)',
  '  strong fair tick',
  '  allow Deadlock',
  '  constraint bounded',
  '  view state_view',
  '  check safe',
  '  expect Holds for safe',
  '  run small',
  '}',
  'scenario small { count = 1 }',
  'process worker(values) tracks phase: Phase start Ready {',
  '  Ready',
  '}',
}, fixture)
open(fixture)
check("env action tick", "env", "taliaEnvironmentKeyword")
check("derived positive", "derived", "taliaDerivedKeyword")
check("derived positive", "positive", "taliaDerivedName")
check("assert value_nonnegative", "assert", "taliaGuard")
check("invariant bounded", "unreachable", "taliaGuard")
check("update reset", "update", "taliaUpdateKeyword")
check("update reset", "reset", "taliaUpdateName")
check("when value", "when", "taliaConditional")
check("when value", "if", "taliaConditional")
check("when value", "else", "taliaConditional")
check("spec main", "spec", "taliaSpecKeyword")
check("spec main", "main", "taliaSpecName")
check("fair tick", "fair", "taliaFairness")
check("strong fair", "strong", "taliaFairness")
check("symmetric values", "symmetric", "taliaSpecClause")
check("allow Deadlock", "allow", "taliaSpecClause")
check("constraint bounded", "constraint", "taliaSpecClause")
check("view state_view", "view", "taliaSpecClause")
check("check safe", "check", "taliaSpecClause")
check("expect Holds", "expect", "taliaSpecClause")
check("run small", "run", "taliaSpecClause")
check("scenario small", "scenario", "taliaScenarioKeyword")
check("scenario small", "small", "taliaScenarioName")
check("const filtered", "|", "taliaBindingSeparator")
check("const mapped", "|->", "taliaMapFill")
check("const words", "union", "taliaSetOperator")
check("const words", "intersect", "taliaSetOperator")
check("const words", "-", "taliaSetOperator")
check("const arithmetic", "abs", "taliaIntFunction")
check("const arithmetic", "//", "taliaArithmeticOperator")
check("const arithmetic", "^", "taliaArithmeticOperator")
check("const subset", "subseteq", "taliaSetOperator")
check("const absent", "notin", "taliaSetOperator")
check("const fallback", "??", "taliaOptionOperator")
check("state optional", "?", "taliaOptionOperator")
check("const transformed", "option.map", "taliaOptionFunction", 7)
check("const leader", "pick", "taliaPick")
check("invariant available", "enabled", "taliaEnabled")
check("requires value", "requires", "taliaContract")
check("decreases value", "decreases", "taliaContract")
check("process worker", "process", "taliaProcessKeyword")
check("process worker", "tracks", "taliaProcessClause")
check("process worker", "start", "taliaProcessClause")

local vocabulary = '# action always as assert assume case choose check const constraint derived decreases enabled env eventually fair False fn for if in init inst invariant let maps else next notin param pub reach refines require requires scenario spec state step symmetric temporal True type unreachable update use view when allow expect on run pick strong process tracks start all any <=> => || && ?? == != <= >= < > + - * // % ^ ! ? = | |-> -> union intersect subseteq'
for _, token in ipairs({
  'action', 'always', 'as', 'assert', 'assume', 'case', 'choose', 'const', 'derived', 'env', 'eventually',
  'fair', 'False', 'fn', 'for', 'if', 'in', 'init', 'inst', 'invariant', 'let', 'maps', 'else',
  'next', 'param', 'pub', 'reach', 'refines', 'require', 'requires', 'decreases', 'scenario', 'spec', 'state', 'step', 'symmetric',
  'temporal', 'True', 'type', 'unreachable', 'update', 'use', 'view', 'when', 'allow', 'check', 'constraint', 'expect', 'on', 'run', 'pick', 'enabled',
  'strong', 'process', 'tracks', 'start', 'all', 'any', '<=>', '=>', '||', '&&', '??', '==', '!=', '<=', '>=',
  '<', '>', '+', '-', '*', '//', '%', '^', '!', '?', '=', '|', '|->', '->', 'union',
  'intersect', 'subseteq', 'notin',
}) do
  check(vocabulary, token, "taliaComment")
end

local gleam = output .. "/unchanged.gleam"
vim.fn.writefile({ 'pub fn main() { "next" }' }, gleam)
open(gleam)
assert(vim.bo.filetype == "gleam")
assert(vim.b.current_syntax == "gleam")
check("pub fn main", "next", "gleamString")

open(project .. "/examples/public/reference/Simple.tla")
assert(vim.bo.filetype == "tla")
assert(vim.filetype.match({ filename = "legacy.talia" }) ~= "talia")
print(string.format("%d current-syntax token checks passed; .gleam and .tla filetypes preserved.", checks))
