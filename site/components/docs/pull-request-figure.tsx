'use client';

import { useState } from 'react';

const routes = [
  {
    name: 'Fork PR',
    start: 'Run approved',
    z3: 'Actions cache',
    detail: 'After approval, the fork builds on Blacksmith and reuses the same verified Z3 ZIP as a maintainer PR.',
  },
  {
    name: 'Maintainer PR',
    start: 'PR opened',
    z3: 'Actions cache',
    detail: 'CI starts automatically. The build uses the same cached Z3 library as an approved fork PR.',
  },
  {
    name: 'Push to main',
    start: 'PR merged',
    z3: 'Private R2',
    detail: 'The protected build verifies the R2 download and saves the ZIP for all pull requests.',
  },
];

export function PullRequestFigure() {
  const [selected, setSelected] = useState(0);
  const route = routes[selected];
  return (
    <figure className="not-prose @container my-7 border-y border-[var(--rule-strong)] py-5 text-[var(--ink)]">
      <fieldset aria-label="Compare CI runs" className="flex flex-wrap justify-center gap-1 font-sans text-sm">
        {routes.map(({ name }, i) => (
          <button
            type="button"
            key={name}
            aria-pressed={selected === i}
            onClick={() => setSelected(i)}
            className="cursor-pointer rounded-sm px-2.5 py-1.5 hover:underline aria-pressed:bg-[var(--ink)] aria-pressed:text-[var(--paper)] focus-visible:outline-2 focus-visible:outline-offset-2"
          >
            {name}
          </button>
        ))}
      </fieldset>
      <div aria-live="polite" aria-atomic="true">
        <ol className="my-5 grid gap-0 font-sans text-[15px] @lg:grid-cols-5 @lg:text-center">
          {[
            ['01', 'Start', route.start],
            ['02', 'Plan on', 'GitHub'],
            ['03', 'Linux runner', 'Blacksmith'],
            ['04', 'Z3 library', route.z3],
            ['05', 'Required check', 'CI result'],
          ].map(([number, label, value], i) => (
            <li
              className="relative grid grid-cols-[2rem_1fr] items-center gap-x-3 py-2 @lg:flex @lg:flex-col @lg:gap-1 @lg:py-0"
              key={number}
            >
              {i > 0 && (
                <span
                  aria-hidden="true"
                  className="absolute top-[calc(-50%+1rem)] left-4 h-[calc(100%-2rem)] w-px bg-[var(--ink-2)] @lg:top-4 @lg:right-[calc(50%+1rem)] @lg:left-auto @lg:h-px @lg:w-[calc(100%-2rem)]"
                />
              )}
              <span
                aria-hidden="true"
                className="row-span-2 grid size-8 place-items-center rounded-full border border-[var(--ink-2)] font-mono text-xs"
              >
                {number}
              </span>
              <span className="text-sm text-[var(--ink-2)] @lg:mt-1">{label}</span>
              <strong className="font-semibold">{value}</strong>
            </li>
          ))}
        </ol>
        <p className="m-0 border-l-2 border-[var(--mark-ink)] bg-[var(--sunk)] px-4 py-3 text-[15px] leading-snug">
          {route.detail}
        </p>
      </div>
      <figcaption className="mt-3 text-sm text-[var(--ink-2)]">
        This example uses Blacksmith. Both PRs compile Z3 from source only if the cached ZIP is missing or fails
        verification.
      </figcaption>
    </figure>
  );
}
