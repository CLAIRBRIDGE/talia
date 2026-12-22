import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { createMDX } from 'fumadocs-mdx/next';

const withMDX = createMDX();

// The engine's address carries a hash of its bytes, so that a browser or a cache never serves an old talia.wasm to a
// page of a new build (lib/talia-core.ts).
const wasm = path.resolve(import.meta.dirname, 'public/talia/talia.wasm');
const wasmTag = existsSync(wasm) ? createHash('sha256').update(readFileSync(wasm)).digest('hex').slice(0, 12) : '';

/** @type {import('next').NextConfig} */
const config = {
  output: 'export',
  env: { TALIA_WASM_TAG: wasmTag },
  reactStrictMode: true,
  // The docs are read from ../docs (the repo's own docs folder), so the workspace root is the repo.
  turbopack: {
    root: path.resolve(import.meta.dirname, '..'),
    // The page modules that fumadocs-mdx makes for ../docs import fumadocs-core/server (since fumadocs-mdx 15.6).
    // A module under ../docs does not find site/node_modules, so the import is pointed there (paths from site/).
    resolveAlias: {
      'fumadocs-core/server': {
        browser: './node_modules/fumadocs-core/dist/server.browser.js',
        default: './node_modules/fumadocs-core/dist/server.js',
      },
    },
  },
  outputFileTracingRoot: path.resolve(import.meta.dirname, '..'),
  // `next dev` refuses its scripts to a page opened from another host. TALIA_DEV_ORIGINS=host1,host2 allows them.
  allowedDevOrigins: process.env.TALIA_DEV_ORIGINS?.split(',') ?? [],
};

export default withMDX(config);
