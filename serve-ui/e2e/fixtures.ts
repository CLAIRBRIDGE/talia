import { type BrowserContextOptions, test as base, expect, type Page } from '@playwright/test';
import { launch } from '../playwright-server';
import { withServer } from './start-server';

export type Open = (
  model: string,
  options?: BrowserContextOptions,
  prepare?: (page: Page) => Promise<void>,
) => Promise<Page>;

const host = 'talia.test';
export const test = base.extend<{ dev: number; open: Open }>({
  browser: [
    // biome-ignore lint/correctness/noEmptyPattern: Playwright reads fixture names from this pattern.
    async ({}, use) => {
      const session = await launch({ resolve: { [host]: '127.0.0.1' } });
      try {
        console.log('Workbench Chromium', session.browser.version());
        await use(session.browser);
      } finally {
        await session.close();
      }
    },
    { scope: 'worker' },
  ],

  // biome-ignore lint/correctness/noEmptyPattern: Playwright reads fixture names from this pattern.
  dev: async ({}, use) => withServer(use),
  open: async ({ browser, dev }, use, info) => {
    const pages: Page[] = [];
    const errors: string[] = [];
    const origin = `http://${host}:${dev}`;
    const open: Open = async (model, options, prepare) => {
      const page = await browser.newPage({ viewport: { width: 1400, height: 900 }, ...options });
      pages.push(page);
      const log = (message: string) => {
        errors.push(`${model}: ${message.slice(0, 1024)}`);
        if (errors.length > 20) errors.shift();
      };
      // loops has no recorded check. Match Chromium's resource message to the actual 404 response.
      let missingChecks = 0;
      const check = `${origin}/api/check`;
      page.on('response', (response) => {
        if (response.status() < 400) return;
        if (
          model === 'loops' &&
          response.url() === check &&
          response.request().method() === 'POST' &&
          response.status() === 404
        ) {
          missingChecks++;
          return;
        }
        log(`${response.status()} ${response.url()}`);
      });
      page.on('pageerror', (error) => log(error.stack ?? error.message));
      page.on('console', (message) => {
        if (!['error', 'assert'].includes(message.type())) return;
        const url = message.location().url;
        if (
          missingChecks &&
          url === check &&
          message.text().startsWith('Failed to load resource: the server responded with a status of 404')
        ) {
          missingChecks--;
          return;
        }
        log(`${message.type()} ${url} ${message.text()}`);
      });
      await prepare?.(page);
      await page.goto(`${origin}/?m=${encodeURIComponent(model)}`);
      return page;
    };
    try {
      await use(open);
    } finally {
      if (errors.length)
        await info.attach('browser-errors', { body: errors.join('\n'), contentType: 'text/plain' });
      expect.soft(errors, 'Unexpected browser errors').toEqual([]);
      await Promise.all(pages.map((page) => page.context().close()));
    }
  },
});
