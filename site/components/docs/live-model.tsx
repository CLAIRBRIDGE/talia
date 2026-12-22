import { readFileSync } from 'node:fs';
import path from 'node:path';
import type { ReactNode } from 'react';
import { ModelView } from '@/components/model-view';
import { recorded, recordOf } from '@/lib/recorded';

/* A Talia model's diagram on a docs page: the home page's model view without its source pane (the page shows the code
   already). `file` names a copy in lib/docs-models/ (see PROVENANCE.md there), read at build time; its view and
   diagram layouts are the ones scripts/record-talia.ts recorded for that text, so the diagram is in the HTML. `label`
   names the diagram when a page compares two, `bare` hides the actions and properties lists, and `noHint` hides the
   "hover an action" note. `children` go in the same card under the diagram, such as a fence with the model's check
   output. */
export function LiveModel({
  file,
  label,
  bare = false,
  noHint = false,
  children,
}: {
  file: string;
  label?: string;
  bare?: boolean;
  noHint?: boolean;
  children?: ReactNode;
}) {
  const source = readFileSync(path.join(process.cwd(), 'lib/docs-models', file), 'utf8');
  const record = recordOf(recorded(`docs-${file.replace(/\.tal$/, '')}`), source, `lib/docs-models/${file}`);
  return (
    <div className="not-prose my-8">
      {label && <p className="pb-2 text-[14px] font-medium text-(--ink-2)">{label}</p>}
      <ModelView view={record.view} layouts={record.layouts} diagramOnly bare={bare} noHint={noHint}>
        {children}
      </ModelView>
    </div>
  );
}

/** Live Talia-rendered state machine for `orders.tal` (docs/learn/tutorial.md, Figure 1). */
export function OrderLifecycleFigure() {
  const source = readFileSync(path.join(process.cwd(), 'lib/docs-models', 'orders.tal'), 'utf8');
  const record = recordOf(recorded('docs-orders'), source, 'lib/docs-models/orders.tal');
  return (
    <figure className="not-prose my-8">
      <ModelView view={record.view} layouts={record.layouts} diagramOnly />
      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Status machine of{' '}
        <code className="t-mono text-[0.9em]">orders.tal</code>, rendered by Talia from its{' '}
        <code className="t-mono text-[0.9em]">require</code> and <code className="t-mono text-[0.9em]">next</code>{' '}
        declarations. The box around <code className="t-mono text-[0.9em]">Placed</code> and{' '}
        <code className="t-mono text-[0.9em]">Paid</code> means <code className="t-mono text-[0.9em]">cancel</code> runs
        from either state; hover or tap an action to highlight its transitions.
      </figcaption>
    </figure>
  );
}
