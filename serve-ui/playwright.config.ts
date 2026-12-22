import { realpathSync } from 'node:fs';
import { defineConfig } from '@playwright/test';

process.env.TALIA_WASM = realpathSync(
  process.env.TALIA_WASM ?? '../target/wasm32-unknown-unknown/wasm-release/talia.wasm',
);

export default defineConfig({
  testDir: './e2e',
  testMatch: '**/*.pw.ts',
  outputDir: 'test-results',
  reporter: 'list',
  forbidOnly: !!process.env.CI,
  timeout: 60_000,
  expect: { timeout: 10_000 },
  use: {
    actionTimeout: 5_000,
    navigationTimeout: 15_000,
    screenshot: 'only-on-failure',
    trace: { mode: 'retain-on-failure', sources: false },
  },
});
