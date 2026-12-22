import { Children, type ReactNode } from 'react';

/* Two languages side by side, row by row (docs/learn/migrate.mdx). The children are code blocks that
   alternate: left, right, left, right. Each pair shares a grid row, so matching parts line up. On a phone the pairs
   stack, and each block gets its language as a label. */
export function Compare({ left, right, children }: { left: string; right: string; children: ReactNode }) {
  const blocks = Children.toArray(children).filter((child) => typeof child !== 'string' || child.trim() !== '');
  return (
    <div className="t-compare not-prose my-8">
      <div className="t-compare-head" aria-hidden>
        <span>{left}</span>
        <span>{right}</span>
      </div>
      <div className="t-compare-grid">
        {blocks.map((block, i) => (
          // biome-ignore lint/suspicious/noArrayIndexKey: the blocks are fixed page content, never reordered
          <div key={i} className="t-compare-cell">
            <span className="t-compare-label">{i % 2 === 0 ? left : right}</span>
            {block}
          </div>
        ))}
      </div>
    </div>
  );
}
