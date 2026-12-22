import { expect, test } from 'bun:test';
import { bundle } from './build';

test('src/serve/ui.html is the build of this source', async () => {
  const committed = await Bun.file(`${import.meta.dir}/../src/serve/ui.html`).text();
  // The test runner sets NODE_ENV to "test", and the build reads it to pick React's build.
  const mode = process.env.NODE_ENV;
  process.env.NODE_ENV = 'production';
  const built = await bundle();
  process.env.NODE_ENV = mode;
  // Comparing lengths first keeps a failure short: the page is half a megabyte on one line.
  expect(built.length).toBe(committed.length);
  expect(built === committed).toBe(true);
});

test("src/diagram-route.ts is the same file as the site's lib/diagram-route.ts", async () => {
  const here = await Bun.file(`${import.meta.dir}/src/diagram-route.ts`).text();
  const site = await Bun.file(`${import.meta.dir}/../site/lib/diagram-route.ts`).text();
  expect(here === site).toBe(true);
});
