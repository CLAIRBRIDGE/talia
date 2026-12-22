// Checks that each built page shows its text one time: no heading id occurs twice on a page, and no id at all occurs
// twice. A docs page renders its text in two parts (app/docs/[[...slug]]/page.tsx: the text, and the references under
// the links to the other pages); a fault there shows a whole page two times, which the build and the link check accept.
//
// Usage: bun scripts/check-docs-once.ts   (from site/, after `next build`; part of `bun run verify`)
import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';

const out = fileURLToPath(new URL('../out', import.meta.url));
const pages: string[] = [];
const walk = (dir: string) => {
  for (const name of readdirSync(dir)) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) walk(p);
    else if (name.endsWith('.html')) pages.push(p);
  }
};
walk(out);

const repeated = (ids: string[]) => [...new Set(ids.filter((id, i) => ids.indexOf(id) !== i))];
const problems: string[] = [];
let headings = 0;
for (const page of pages) {
  // The markup of the page, without the data that the framework puts into script elements at its end.
  const html = readFileSync(page, 'utf8').replace(/<script\b[\s\S]*?<\/script>/g, '');
  const onHeadings = [...html.matchAll(/<h[1-6]\b[^>]*?\sid="([^"]+)"/g)].map((m) => m[1]);
  const all = [...html.matchAll(/<[a-zA-Z][^>]*?\sid="([^"]+)"/g)].map((m) => m[1]);
  headings += onHeadings.length;
  const twice = repeated(onHeadings);
  const where = relative(out, page);
  if (twice.length)
    problems.push(
      `${where}: ${twice.length} of ${new Set(onHeadings).size} heading ids occur more than once (${twice.slice(0, 4).join(', ')})`,
    );
  else if (repeated(all).length)
    problems.push(`${where}: the id ${repeated(all).slice(0, 4).join(', ')} occurs more than once`);
}
if (problems.length) {
  console.error(`A page shows a part of its text more than once:\n  ${problems.join('\n  ')}`);
  process.exit(1);
}
console.log(`Each of the ${pages.length} pages shows its text once: ${headings} headings, no id twice.`);
