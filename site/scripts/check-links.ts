// Checks the links of the built site (out/, after `next build`): every link and source inside the site must name a
// file of the build, and every #fragment must name an id on its target page. Links to other sites are not fetched.
//
// Usage: bun scripts/check-links.ts [out]
import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs';
import { join, relative, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const site = fileURLToPath(new URL('..', import.meta.url));
const out = resolve(process.argv[2] ?? join(site, 'out'));
if (!existsSync(out)) {
  console.error(`No build at ${out}; run next build first.`);
  process.exit(1);
}

function* html(dir: string): Generator<string> {
  for (const name of readdirSync(dir)) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) yield* html(p);
    else if (name.endsWith('.html')) yield p;
  }
}

/** The file that a path of the site serves, as the static host serves it: the file, NAME.html, or index.html in the folder NAME. */
function target(path: string): string | null {
  const clean = decodeURIComponent(path).replace(/\/$/, '');
  for (const p of [clean, `${clean}.html`, `${clean}/index.html`]) {
    const file = join(out, p);
    if (existsSync(file) && statSync(file).isFile()) return file;
  }
  return null;
}

const ids = new Map<string, Set<string>>();
function idsOf(file: string): Set<string> {
  let set = ids.get(file);
  if (!set) {
    set = new Set([...readFileSync(file, 'utf8').matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]));
    ids.set(file, set);
  }
  return set;
}

const problems: string[] = [];
let links = 0;
for (const page of html(out)) {
  const text = readFileSync(page, 'utf8');
  const here = `/${relative(out, page)
    .replace(/(^|\/)index\.html$/, '')
    .replace(/\.html$/, '')}`;
  for (const m of text.matchAll(/\s(?:href|src)="([^"]+)"/g)) {
    const url = m[1].replace(/&amp;/g, '&');
    if (/^(?:[a-z]+:|\/\/)/i.test(url)) continue;
    links++;
    const [pathAndQuery, fragment] = url.split('#', 2);
    const path = pathAndQuery.split('?')[0];
    const resolved = path === '' ? here : path.startsWith('/') ? path : new URL(path, `https://x${here}/`).pathname;
    const file = target(resolved);
    if (!file) {
      problems.push(`${here}: ${url} names no file of the build`);
      continue;
    }
    if (fragment && file.endsWith('.html') && !idsOf(file).has(decodeURIComponent(fragment)))
      problems.push(`${here}: ${url} names no id on ${resolved}`);
  }
}
if (problems.length) {
  console.error(`${problems.length} broken links of ${links}:\n  ${[...new Set(problems)].join('\n  ')}`);
  process.exit(1);
}
console.log(`All ${links} links inside the site resolve.`);
