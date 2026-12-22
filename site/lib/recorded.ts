import { readFileSync } from 'node:fs';
import path from 'node:path';
import { fromView, type ModelView, type ViewV1 } from '@/lib/model-view';
import type { CheckReport } from '@/lib/talia-core';

/* The recorded Talia output (scripts/record-talia.ts), read at build time. Each record is one text the site shows,
   with its view, the layouts of its diagrams and, where the page shows a check, its talia check report. A page passes
   the records of a model to its client component, which finds the record of the text it shows. */

export type RecordedText = {
  file: string;
  text: string;
  view: ModelView;
  layouts: Record<string, string>;
  report: CheckReport | null;
};

/** The records of one model: `simple`, `docs-<file>` or `learn-<slug>`. A model without records stops the build. */
export function recorded(key: string): RecordedText[] {
  const raw = JSON.parse(readFileSync(path.join(process.cwd(), 'lib/recorded', `${key}.json`), 'utf8')) as {
    file: string;
    text: string;
    view: ViewV1;
    layouts: Record<string, string>;
    report: CheckReport | null;
  }[];
  return raw.map((r) => ({ ...r, view: fromView(r.view, r.file, r.text) }));
}

/** The record of `text` among `records`, or a build error that names the model. */
export function recordOf(records: RecordedText[], text: string, what: string): RecordedText {
  const r = records.find((x) => x.text === text);
  if (!r) throw new Error(`${what} has no recorded Talia output for its text. Run: bun run talia:record`);
  return r;
}

/** The layouts of all `records` in one map. A key is the layout engine's input, so two records never disagree. */
export const allLayouts = (records: RecordedText[]) => Object.assign({}, ...records.map((r) => r.layouts));
