import { machineGroups } from './diagram';
import type { Model } from './types';

/** Preserve declaration order, including unused init values. Older payloads may omit state. */
export function overviewVariables(model: Model) {
  const names = new Set(model.state?.map((v) => v.name));
  const writes = new Set(model.actions.flatMap((a) => a.writes));
  const reads = new Set(model.actions.flatMap((a) => a.reads));
  for (const machine of model.machines) names.add(machine.state);
  for (const name of [...reads, ...writes, ...model.properties.flatMap((p) => p.reads)]) names.add(name);
  return {
    inputs: [...names].filter((name) => !writes.has(name)),
    reads: [...names].filter((name) => writes.has(name) && reads.has(name)),
    writes: [...names].filter((name) => writes.has(name)),
  };
}

/** Keep small examples and compact per-key protocols on their existing diagrams. */
export function opensOverview(model: Model): boolean {
  if (model.actions.length < 2) return false;
  const { writes } = overviewVariables(model);
  const { auto } = machineGroups(model);
  return (
    writes.length > 2 && !(auto.some((m) => m.map) && auto.length <= 2 && writes.length - auto.length <= 2)
  );
}
