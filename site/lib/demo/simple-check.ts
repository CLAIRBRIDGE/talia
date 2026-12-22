/* The check that a model view with `checks` shows for simple.tal: the companion file, the scenario and the one-line
   fault that the "Break it" switch writes. components/model-results.tsx shows the result. No page shows that view
   today, and no record is made for it. */

export const SCENARIO = 'two_workers';
export const EXECUTION_FILE = 'simple-execution.tal';
export const EXECUTION = `use simple *

spec main {
  expect Counterexample for everyone_eventually_finishes
}

scenario two_workers {
  worker_count = 2
}
`;

export const BUG_FROM = "observed'[id] = published[neighbor]";
export const BUG_TO = "observed'[id] = False";
