// The shapes `talia serve` sends. src/serve/PROTOCOL.md is the reference; these cover the fields this page reads.

export type Source = { file: string; line: number; column?: number };

/** A checker value. Scalars come as they are, and anything else is tagged by its kind. */
export type Value =
  | string
  | number
  | boolean
  | null
  | { map: { key: Value; value: Value }[] }
  | { set: Value[] }
  | { tuple: Value[] }
  | { list: Value[] }
  | { sequence: Value[] }
  | { record: string; fields?: Record<string, Value> };

export type Argument = { name?: string; value: Value };
export type Change = { path: string; before?: Value; after: Value };

export type TraceStep = {
  action: { name: string; call?: string; arguments: Argument[]; source?: Source | null };
  changes: Change[];
  index: number;
  initial: boolean;
};

export type Trace = {
  steps: TraceStep[];
  end?: { kind: 'loop' | 'stuttering'; step: number } | null;
};

export type DiagnosisAction = {
  name: string;
  arguments: Argument[];
  env?: boolean;
  enabled_pattern?: string;
  from_step?: number;
  suggested_fairness?: string;
  clause?: string;
  step_calls?: boolean;
  own_guard?: boolean;
};

export type Job = {
  property: string;
  scenario: string;
  expected?: string;
  actual: string;
  matched?: boolean | null;
  reason?: string | null;
  incomplete?: boolean | Record<string, unknown> | null;
  bound?: number | null;
  engine?: string;
  states?: number | null;
  transitions?: number | null;
  source?: Source | null;
  error?: string;
  trace?: Trace | null;
  diagnosis?: { kind: string; actions: DiagnosisAction[]; loop_actions?: string[] } | null;
  depends_on?: { text: string; meaning?: string; source: Source }[];
  dependency_note?: string;
  /** The view of the job's spec. `conditional` says that the result holds only if the view is safe. */
  view?: {
    name: string;
    state: string;
    applied: boolean;
    conditional?: string;
    reason?: string;
    accepted: boolean;
  };
};

/** One step from a variable to a leaf of its value: a map key, or a field of a record of one constructor. */
export type GraphStep = { key: Value } | { record: string; field: string };

/** The explored graph, each leaf value stored once for its path. A state is a row with one cell for each path: an
    index into that path's values, or null where the state has no value there. A state's id is its position. `edges`
    holds flat triples of from, to and an index into `actions`. */
export type Graph = {
  variables: string[];
  paths: { variable: number; steps: GraphStep[] }[];
  values: Value[][];
  states: (number | null)[][];
  initial: number[];
  actions: { action: string; line: number }[];
  edges: number[];
};

export type Warning = string | { kind?: string; message?: string; source?: Source | null };

export type Report = {
  protocol?: string;
  jobs: Job[];
  graph?: Graph;
  /** Terminal rows from the same native check when the graph exceeds the page limit. */
  decision_flow?: import('./decision').DecisionTable;
  graph_omitted?: 'too_many_states' | 'incomplete' | 'engine';
  /** The server keeps the graph, and sends the grid from `POST /api/grid`. */
  graph_kept?: boolean;
  /** The run id of a result whose graph the server keeps; a grid request names it. */
  run?: number;
  warnings?: Warning[];
  diagnostics?: Diagnostic[];
  busy?: boolean;
  selection?: { scenario?: string[]; property?: string[] };
  /** The server kept this result from an earlier request: no new search ran. */
  cached?: boolean;
  /** The result comes from this file, given to `talia serve --report`. */
  report_file?: string;
  /** The report as `talia check` prints it. */
  human?: string;
  /** The cause of the stop of a run that stopped (`talia-check-v1`); absent when it finished. */
  stopped?: string;
};

export type Diagnostic = {
  stage?: string;
  message: string;
  source?: (Source & { column: number }) | null;
};

export type CardItem = {
  kind: string;
  target: string;
  operator?: string;
  condition?: { source: string; span?: Source | null } | null;
  value?: { source: string; span?: Source | null } | null;
  call?: { source: string; span?: Source | null } | null;
  label?: string;
  items?: CardItem[];
};

export type ModelAction = {
  name: string;
  env?: boolean;
  card: CardItem[];
  reads: string[];
  writes: string[];
  parameters?: { name: string }[];
  source?: Source | null;
};

export type DiagramNode = { name: string; kind: string; initial: boolean; source?: Source | null };

export type DiagramEdge = {
  action: string;
  from: string;
  to: { kind: string; name?: string; source?: string | null };
  preserves?: boolean;
  qualifier?: string;
  condition?: { source: string } | null;
  delta_full?: { target: string; value?: { span?: { file?: string; start?: number } } | null }[];
  /** Actions that only run this arrow's action, so that it stands for them too. */
  also?: string[];
};

export type Instances = { keys: unknown[]; total: number; generic: boolean };

export type MachineKind = 'enum' | 'tags' | 'bool';

export type Machine = {
  state: string;
  kind?: MachineKind;
  enum?: string;
  domain?: string;
  map?: boolean;
  trivial?: boolean;
  nodes: DiagramNode[];
  edges: DiagramEdge[];
  instances?: Instances;
  scenario_instances?: { scenario: string; instances: Instances }[];
  unchanged_by?: string[];
  source?: Source | null;
};

export type TemporalPart = {
  operator: string;
  body: { source: string; span?: Source | null };
};

export type Property = {
  name: string;
  kind: string;
  reads: string[];
  /** The body as written. The first line starts at `span.column`; the others keep the file's indentation. */
  body?: { source: string; span?: { column: number } | null } | null;
  /** AST-extracted temporal sub-expressions sent by the server for temporal properties. */
  parts?: TemporalPart[];
  source?: Source | null;
};

/** A state variable as the view lists it: `domain` is the declared domain of its keys, or null when it has none. */
export type StateVariable = { name: string; domain?: string | null; type?: string };

export type Model = {
  machines: Machine[];
  actions: ModelAction[];
  properties: Property[];
  state?: StateVariable[];
};

export type RefinesMapEntry = {
  state: string;
  text: string | null;
  source?: Source | null;
};

export type RefinesClause = {
  spec: string;
  instance: string;
  reference: string;
  indexed: boolean;
  maps: RefinesMapEntry[];
  job: string;
};

export type RefinementOmittedReason =
  | 'not_requested'
  | 'incomplete'
  | 'too_many_states'
  | 'too_many_groups'
  | 'engine'
  | 'not_run'
  | 'report_file'
  | 'scenarios'
  | 'specs'
  | 'indexed'
  | 'symmetric'
  | 'unproved_view'
  | (string & {});

export type RefinementGroup = {
  key: Record<string, Value>;
  count: number;
  initial: number;
  initial_failed: number;
  initial_errors?: number;
  states?: number[];
};

export type RefinementState = {
  id: number;
  group?: number;
  initial: boolean;
  values: Record<string, Value>;
  reference_init?: boolean | null;
};

export type RefinementInternal = {
  group: number;
  count: number;
  actions: Record<string, number>;
  edges?: [number, number, string][];
};

export type RefinementCrossing = {
  from: number;
  to: number;
  reference_step?: boolean | null;
  count: number;
  actions: Record<string, number>;
  edges?: [number, number, string][];
};

export type RefinementError =
  | { check: 'init'; state: number; error: string }
  | { check: 'step'; from: number; to: number; action: string; error: string };

export type RefinementViolation = {
  job: string;
  action: string;
  crossing?: number;
  before: Record<string, Value>;
  after: Record<string, Value>;
};

export type RefinementNoValue = {
  state: number;
  error: string;
};

export type RefinementOmitted = {
  protocol?: string;
  instance: string;
  omitted: RefinementOmittedReason;
};

export type RefinementViewData = {
  protocol?: string;
  instance: string;
  omitted?: null;
  form: 'full' | 'counts';
  full_limit_bytes: number;
  full_bytes: number;
  state_count: number;
  groups: RefinementGroup[];
  states?: RefinementState[];
  internal: RefinementInternal[];
  crossing: RefinementCrossing[];
  no_value: RefinementNoValue[];
  errors?: RefinementError[];
  violation?: RefinementViolation | null;
};

export type RefinementAnswer = RefinementOmitted | RefinementViewData;

export type StateGraphOmittedReason =
  | 'not_run'
  | 'not_requested'
  | 'incomplete'
  | 'too_many_states'
  | 'engine'
  | 'scenarios'
  | 'specs'
  | 'report_file'
  | 'too_large'
  | (string & {});

export type StateGraphState = {
  id: number;
  initial: boolean;
  values: Record<string, Value>;
};

export type StateGraphTrace = {
  job: string;
  states: (number | null)[];
  loop?: number | null;
};

export type StateGraphTraceOmitted = {
  job: string;
  reason: 'reduced' | 'not_stored' | (string & {});
};

export type StateGraphOmitted = {
  protocol?: string;
  limit_bytes?: number;
  bytes?: number;
  omitted: StateGraphOmittedReason;
};

export type StateGraphData = {
  protocol?: string;
  limit_bytes: number;
  bytes: number;
  state_count: number;
  states: StateGraphState[];
  edges: [number, number, string][];
  reduced?: 'symmetric' | 'view' | (string & {}) | null;
  traces?: StateGraphTrace[];
  traces_omitted?: StateGraphTraceOmitted[];
  omitted?: null;
};

export type StateGraphAnswer = StateGraphOmitted | StateGraphData;

export type ModelPayload = {
  protocol?: string;
  sources?: string[];
  scenarios?: string[];
  unrun_scenarios?: string[];
  refines?: RefinesClause[];
  model: Model | null;
  diagnostics?: Diagnostic[];
};

export type Transition = {
  action: string;
  arguments: Argument[];
  source?: Source | null;
  changes: Change[];
  successor: string;
};

export type BlockedAction = {
  action: string;
  guards: Source[];
};

export type StepState = { id: string; values: { name: string; value: Value }[] };
