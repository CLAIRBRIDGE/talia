import { readFile } from 'node:fs/promises';
import { expect } from '@playwright/test';
import { camera, settle } from './controls';
import { test } from './fixtures';

test('A kept result leaves the toolbar, checks and overview in place', async ({ open }) => {
  const kept = Promise.withResolvers<void>();
  const page = await open('large_fails', { viewport: { width: 1312, height: 920 } }, async (page) => {
    await page.route('**/api/check', async (route) => {
      const result = JSON.parse(await readFile('fixtures/large_fails.check.json', 'utf8'));
      await kept.promise;
      await route.fulfill({ json: { ...result, cached: true, human: 'Check output' } });
    });
  });
  const layout = async () => {
    await settle(page);
    return {
      toolbar: await page.locator('.toolbar').boundingBox(),
      rail: await page.locator('.rail').boundingBox(),
      overview: await page.locator('.ov-title').boundingBox(),
      camera: await camera(page),
    };
  };
  await expect(page.locator('.overview')).toBeVisible();
  await expect(page.locator('#verdict')).toHaveText('Not checked yet.');
  const before = await layout();
  kept.resolve();
  await expect(page.locator('#verdict')).toContainText('kept result');
  await expect(page.locator('.counts')).toBeVisible();
  await expect(page.locator('.output-toggle')).toBeInViewport();
  await expect(page.locator('[data-region="states"]')).toBeAttached();
  expect(await layout()).toEqual(before);
});

test('The Talia wordmark toggles the sidebar by pointer and keyboard', async ({ open }) => {
  const page = await open('tickets');
  const logo = page.getByRole('button', { name: /Talia — .* sidebar/ });
  await expect(logo.locator('svg')).toHaveAccessibleName('Talia');
  await logo.click();
  await expect(logo).toHaveAttribute('aria-expanded', 'false');
  await expect(page.locator('.rail')).toBeHidden();
  await logo.press('Enter');
  await expect(logo).toHaveAttribute('aria-expanded', 'true');
  await expect(page.locator('.rail')).toBeVisible();
  await page.keyboard.press('[');
  await expect(page.locator('.rail')).toBeHidden();
});

test('Overview isolates each direction, pins a variable and follows the trace', async ({ open }) => {
  const page = await open('large_fails', { reducedMotion: 'reduce' });
  const view = page.locator('[data-region="overview"]');
  await expect(view.locator('[data-live].action')).toContainText('fail');
  await expect(view.locator('[data-live].write')).toHaveText('stage');
  await page.keyboard.press('ArrowLeft');
  await expect(view.locator('[data-live].action')).toContainText('finish');
  await expect(view.locator('[data-live].write')).toHaveCount(2);
  const finish = view.getByRole('button', { name: 'Action finish' });
  await finish.hover();
  await expect(view.locator('.read:not([data-dim])')).toHaveText('stage');
  await expect(view.locator('.write:not([data-dim])')).toHaveCount(2);
  await expect(view.locator('.ov-links path')).toHaveCount(3);
  const stage = view.getByRole('button', { name: 'Write stage' });
  await stage.click();
  await page.mouse.move(5, 5);
  await expect(stage).toHaveAttribute('aria-pressed', 'true');
  await expect(view.locator('.ov-guard')).toHaveCount(1);
  await expect(view.locator('.property:not([data-dim])')).toContainText('not_bad');
  await expect(view.locator('.action:not([data-dim])')).toHaveCount(3);
  await page.keyboard.press('Escape');
  await expect(view.locator('[data-dim]')).toHaveCount(0);
  await finish.press('Enter');
  await expect(finish).toHaveAttribute('aria-pressed', 'true');
  await finish.press('Space');
  await expect(finish).toHaveAttribute('aria-pressed', 'false');
  await view.getByRole('button', { name: 'Remove system overview' }).click();
  await expect(page.locator('.m-title')).toHaveText('stage');
});

test('Inspector toggles and unwritten enums stay available beside a tutorial', async ({ open }) => {
  const page = await open('tickets', { reducedMotion: 'reduce' }, async (page) => {
    await page.clock.install();
    await page.route('**/api/model', async (route) => {
      const payload = JSON.parse(await readFile('fixtures/tickets.model.json', 'utf8'));
      const { model } = payload;
      model.state.push(...Array.from({ length: 40 }, (_, i) => ({ name: `setting${i}`, type: 'Bool' })));
      model.machines.push({ ...model.machines[0], state: 'setting0', map: false, edges: [] });
      await route.fulfill({ json: payload });
    });
  });
  await expect(page.locator('.m-title')).toHaveText('stage[buyers]');
  await expect(page.locator('.machines-note')).toContainText('Not written by any action: setting0');
  await expect(page.locator('.overview')).toHaveCount(0);
  const check = page.locator('#checks .row').first();
  await check.click();
  await expect(check).toHaveAttribute('aria-expanded', 'true');
  const list = page.locator('.rail-state-list');
  await expect(list).toBeHidden();
  await page.locator('.rail-declarations summary').click();
  await expect(list).toBeVisible();
  expect(await list.evaluate((el) => el.scrollHeight > el.clientHeight)).toBe(true);
  await expect(page.locator('#checks .row').nth(1)).toBeInViewport();
  await check.press('Space');
  await expect(check).toHaveAttribute('aria-expanded', 'false');
  await expect(page.locator('.check-text')).toHaveCount(0);
  await page.getByRole('tab', { name: /Actions/ }).click();
  const action = page.locator('#actions .row').first();
  await action.click();
  await expect(action).toHaveAttribute('aria-expanded', 'true');
  await action.click();
  await expect(action).toHaveAttribute('aria-expanded', 'false');
  await page.locator('.add-grid').click();
  await page.getByRole('option', { name: 'Machine: setting0' }).click();
  await expect(page.locator('.m-title')).toHaveCount(2);
  await page.getByRole('button', { name: 'Remove machine setting0' }).click();
  await expect(page.locator('.m-title')).toHaveCount(1);
  await page.clock.fastForward(301);
  await page.locator('.add-grid').click();
  await page.getByRole('option', { name: 'System overview' }).click();
  await expect(page.locator('.ov-item.input')).toHaveCount(40);
  for (let i = 0; i < 8; i++) await page.getByRole('button', { name: 'Zoom out' }).click();
  const note = await page.locator('.machines-note').boundingBox();
  const first = await page.locator('.m-title').first().boundingBox();
  if (!note || !first) throw new Error('Expected the machine and its disclosure');
  expect(note.y + note.height).toBeLessThanOrEqual(first.y);
});
