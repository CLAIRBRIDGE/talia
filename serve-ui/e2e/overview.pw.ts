import { readFile } from 'node:fs/promises';
import { pipelineGraph, pipelineModel } from '../fixtures/pipeline';
import { expect } from '@playwright/test';
import { projectGraph } from '../src/decision';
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

test('Right click and interrupted pointer gestures never leave the canvas dragging', async ({ open }) => {
  const page = await open('large_fails', { reducedMotion: 'reduce' });
  const canvas = page.locator('#canvas');
  const handle = page.locator('[data-move="overview"]');
  await expect(handle).toBeVisible();
  await settle(page);
  const before = await camera(page);
  const title = page.locator('.ov-title');
  const start = await title.boundingBox();
  for (const target of [title, handle]) {
    await target.hover();
    await page.mouse.down({ button: 'right' });
    await page.mouse.move(650, 410);
    await expect(canvas).not.toHaveClass(/dragging/);
    await page.mouse.up({ button: 'right' });
    expect(await camera(page)).toEqual(before);
    expect(await title.boundingBox()).toEqual(start);
  }

  for (const interruption of ['contextmenu', 'blur', 'pointercancel', 'buttons']) {
    await page.mouse.move(620, 360);
    await page.mouse.down();
    await page.mouse.move(635, 370, { steps: 2 });
    await expect(canvas).toHaveClass(/dragging/);
    const at = await camera(page);
    expect(at).not.toEqual(before);
    if (interruption === 'blur') await page.evaluate(() => window.dispatchEvent(new Event('blur')));
    else if (interruption === 'contextmenu') await canvas.dispatchEvent('contextmenu');
    else {
      await canvas.dispatchEvent(interruption === 'buttons' ? 'pointermove' : 'pointercancel', {
        pointerId: 1,
        buttons: 0,
      });
    }
    await expect(canvas).not.toHaveClass(/dragging/);
    await page.mouse.move(700, 400);
    expect(await camera(page)).toEqual(at);
    await page.mouse.up();
  }

  // A normal pan can still finish over the floating sidebar.
  await page.mouse.down();
  await page.mouse.move(100, 400, { steps: 3 });
  await page.mouse.up();
  await expect(canvas).not.toHaveClass(/dragging/);
  const end = await camera(page);
  await page.mouse.move(700, 430);
  expect(await camera(page)).toEqual(end);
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
  await expect(page.locator('[data-region="machines"] .m-title')).toHaveText('stage');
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
  const machineTitles = page.locator('[data-region="machines"] .m-title');
  await expect(machineTitles).toHaveText('stage[buyers]');
  const source = page.getByRole('button', { name: 'From source' });
  const explanation = page.locator('#machine-source');
  await expect(source).toBeVisible();
  await expect(explanation).toBeHidden();
  await settle(page);
  const title = await machineTitles.boundingBox();
  await source.click();
  await expect(explanation).toBeInViewport();
  await expect(explanation).toContainText('Not written by any action: setting0');
  expect(await machineTitles.boundingBox()).toEqual(title);
  await page.keyboard.press('Escape');
  await expect(explanation).toBeHidden();
  await source.press('Enter');
  await expect(explanation).toBeVisible();
  await source.click();
  await expect(explanation).toBeHidden();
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
  await expect(machineTitles).toHaveCount(2);
  await page.getByRole('button', { name: 'Remove machine setting0' }).click();
  await expect(machineTitles).toHaveCount(1);
  await page.clock.fastForward(301);
  await page.locator('.add-grid').click();
  await page.getByRole('option', { name: 'System overview' }).click();
  await expect(page.locator('.ov-item.input')).toHaveCount(40);
  for (let i = 0; i < 8; i++) await page.getByRole('button', { name: 'Zoom out' }).click();
  const note = await page.locator('.machines-note').boundingBox();
  const first = await machineTitles.first().boundingBox();
  if (!note || !first) throw new Error('Expected the machine and its disclosure');
  expect(note.y + note.height).toBeLessThanOrEqual(first.y);
});

test('The focused overview follows a check, a variable, and its writer without losing the trace', async ({
  open,
}) => {
  const kept = Promise.withResolvers<void>();
  const page = await open('large_fails', { reducedMotion: 'reduce' }, async (page) => {
    await page.route('**/api/model', async (route) => {
      const payload = JSON.parse(await readFile('fixtures/large_fails.model.json', 'utf8'));
      payload.model.properties.push(
        ...Array.from({ length: 5 }, (_, i) => ({
          name: `checks_flag_${i}`,
          kind: 'invariant',
          reads: ['flag'],
        })),
      );
      await route.fulfill({ json: payload });
    });
    await page.route('**/api/check', async (route) => {
      await kept.promise;
      await route.continue();
    });
  });
  const graph = page.locator('.dependencies');
  const details = page.locator('#inspector');
  const check = page.locator('#checks .row').filter({ hasText: 'not_bad' });
  await check.click();
  await expect(graph.locator('.property')).toContainText('not_bad');
  await expect(graph.locator('.variable')).toHaveCount(1);
  await expect(graph.locator('.action')).toHaveCount(3);
  await expect(details.locator('h4').first()).toHaveText('not_bad');
  kept.resolve();
  await expect(graph.locator('.action[data-live]')).toContainText('fail');
  await page.keyboard.press('ArrowLeft');
  await expect(graph.locator('.action[data-live]')).toContainText('finish');
  await graph.getByRole('button', { name: 'variable stage' }).click();
  await expect(details.locator('h4').first()).toContainText('stage');
  await expect(details).toContainText('Last changed at step');
  await expect(check).toHaveClass(/related/);
  await expect(graph.locator('.property')).toContainText('not_bad');
  await graph.getByRole('button', { name: 'action finish' }).first().press('Enter');
  await expect(page.locator('#actions .row[aria-current]')).toHaveText('finish');
  await expect(details.locator('h4').first()).toHaveText('finish');
  await expect(graph.locator('.variable[data-live]')).toHaveCount(2);
  await expect(page.locator('#popover')).toHaveCount(0);
  await graph.getByRole('button', { name: 'Full map' }).click();
  await expect(page.locator('.ov-item.property')).toHaveCount(6);
  await page.getByRole('button', { name: 'Focus', exact: true }).click();
  await expect(graph.locator('.action[data-live]')).toContainText('finish');
  await page.keyboard.press('Escape');
  await expect(graph.locator('.property')).toContainText('not_bad');
  await expect(graph.locator('.action[data-live]')).toContainText('finish');
});

test('A narrow workspace shares one sidebar between checks, steps and details', async ({ open }) => {
  const page = await open('large_fails', { viewport: { width: 820, height: 768 }, reducedMotion: 'reduce' });
  const rail = page.locator('.rail-slot');
  const details = page.locator('#compact-details');
  const steps = page.locator('#compact-steps');
  const switches = page.locator('.compact-switch');
  await expect(steps).toBeVisible();
  await expect(page.locator('.cards')).toBeHidden();
  await expect(steps.locator('[aria-current="step"]')).toBeInViewport();
  const width = await rail.evaluate((el) => el.clientWidth);
  expect(width).toBeLessThan(245);
  await settle(page);
  const before = await camera(page);
  await switches.getByRole('button', { name: 'Details' }).click();
  await expect(steps).toBeHidden();
  await expect(details).toBeVisible();
  await switches.getByRole('button', { name: 'Details' }).click();
  await expect(details).toBeHidden();
  expect(await camera(page)).toEqual(before);
  await page.locator('.ov-item.write').filter({ hasText: 'stage' }).click();
  await expect(details).toBeVisible();
  await expect(details.locator('h4').first()).toContainText('stage');
  await switches.getByRole('button', { name: /Steps/ }).click();
  await steps.getByRole('button', { name: 'Previous step' }).click();
  await expect(steps.locator('[aria-current="step"]')).toContainText('finish');
  await page.keyboard.press('[');
  await expect(rail).toBeHidden();
  await page.keyboard.press('[');
  await expect(rail).toBeVisible();
  await page.setViewportSize({ width: 1440, height: 900 });
  await expect(switches).toHaveCount(0);
  await expect(page.locator('.trace-card')).toBeVisible();
  await expect(page.locator('.details-card')).toBeVisible();
});

test('A person and an agent can arrange both drawings and change the same decision filters', async ({
  open,
}) => {
  const page = await open('large_fails', { reducedMotion: 'reduce' }, async (page) => {
    await page.route('**/api/model', async (route) => {
      const payload = JSON.parse(await readFile('fixtures/large_fails.model.json', 'utf8'));
      await route.fulfill({ json: { ...payload, model: pipelineModel } });
    });
    await page.route('**/api/check', (route) => {
      const request = route.request().postDataJSON();
      if (request.kept) return route.fulfill({ status: 204 });
      expect(request).toMatchObject({ graph: true, decision_flow: true });
      return route.fulfill({
        json: {
          jobs: [{ property: 'safe', scenario: 'main', actual: 'Holds', matched: true }],
          graph_omitted: 'too_many_states',
          decision_flow: projectGraph(pipelineGraph),
        },
      });
    });
  });
  await page.locator('#run').click();
  const send = async (command: unknown) =>
    page.request.post('http://127.0.0.1:' + new URL(page.url()).port + '/__push', {
      data: `event: view\ndata: ${JSON.stringify(command)}\n\n`,
    });
  const views = async () =>
    (await page.request.get('http://127.0.0.1:' + new URL(page.url()).port + '/api/views')).json();
  const total = page.locator('.decision-total');
  const overview = page.locator('[data-region="overview"]');
  await expect(overview).toBeVisible();
  await expect(total).toHaveText('3 paths');
  await page.getByRole('button', { name: 'origin Local' }).click();
  await page.mouse.move(0, 0);
  await expect.poll(async () => (await views()).decision?.matching).toBe(2);
  await send({
    action: 'control',
    control: { action: 'filter', filters: { origin: 'Remote', rush: 'true' } },
  });
  await expect(total).toHaveText('1 of 3 paths');
  await expect(page.getByRole('button', { name: 'accepted true' })).toHaveAttribute('data-off', 'true');
  // Play must resolve the pinned input through actual successors. The first
  // starting state belongs to a different path.
  await page.route('**/api/step/start', (route) =>
    route.fulfill({
      json: {
        scenario: 'main',
        states: pipelineGraph.initial.map((i) => ({
          id: String(i),
          values: pipelineGraph.variables.map((name, j) => ({
            name,
            value: pipelineGraph.values[j][pipelineGraph.states[i][j] ?? 0],
          })),
        })),
      },
    }),
  );
  await page.route('**/api/step/successors', (route) => {
    const { state } = route.request().postDataJSON();
    const transitions =
      state === '6'
        ? [
            {
              action: 'start',
              arguments: [],
              successor: '7',
              changes: [
                { path: 'stage', before: 'Idle', after: 'Busy' },
                { path: 'queue', before: 'Regular', after: 'Priority' },
              ],
            },
          ]
        : state === '7'
          ? [
              {
                action: 'finish',
                arguments: [],
                successor: '8',
                changes: [{ path: 'stage', before: 'Busy', after: 'Done' }],
              },
            ]
          : [];
    return route.fulfill({ json: { transitions } });
  });
  await page.getByRole('button', { name: 'Play example' }).click();
  await expect.poll(async () => (await views()).example).toBe(true);
  await send({ action: 'control', control: { action: 'step', index: 2 } });
  await expect(page.locator('.decision-node[data-trace]')).toHaveText(['Remote', 'Priority', 'false']);
  await page.getByRole('button', { name: 'End', exact: true }).click();
  await expect(page.locator('.decision-node[data-trace]')).toHaveCount(0);
  await send({ action: 'arrange', rows: [['overview', 'decision']] });
  await expect.poll(async () => (await views()).layout?.placed).toBe('by hand');
  await expect(overview).toHaveAttribute('transform', /translate\(0[ ,]+0\)/);
  await send({ action: 'focus', drawing: 'decision' });
  await page.getByRole('button', { name: 'Remove decision flow' }).click();
  await expect(total).toHaveCount(0);
  await expect(overview).toBeVisible();
  await send({ action: 'show', view: { kind: 'decision' } });
  await expect(total).toHaveText('1 of 3 paths');
  await send({ action: 'control', control: { action: 'filter', filters: {} } });
  await expect(total).toHaveText('3 paths');
});

test('Agent playback shares the selected trace and stops on manual input', async ({ open }) => {
  const page = await open('large_fails', { reducedMotion: 'reduce' });
  const control = async (action: string, extra = {}) =>
    page.request.post('http://127.0.0.1:' + new URL(page.url()).port + '/__push', {
      data: `event: view\ndata: ${JSON.stringify({ action: 'control', control: { action, ...extra } })}\n\n`,
    });
  const views = async () =>
    (await page.request.get('http://127.0.0.1:' + new URL(page.url()).port + '/api/views')).json();
  await expect(page.getByRole('button', { name: 'Play steps' })).toBeVisible();
  await control('select', { kind: 'variable', name: 'flag' });
  await expect.poll(async () => (await views()).selection?.name).toBe('flag');
  await control('step', { index: 0 });
  await expect.poll(async () => (await views()).path?.step).toBe(0);
  await control('play');
  await expect(page.getByRole('button', { name: 'Pause playback' })).toBeVisible();
  await expect.poll(async () => (await views()).path?.step).toBe(1);
  await page.getByRole('button', { name: 'Previous step' }).click();
  await expect.poll(async () => (await views()).playing).toBe(false);
  await expect.poll(async () => (await views()).path?.step).toBe(0);
  await control('next');
  await expect.poll(async () => (await views()).path?.step).toBe(1);
});
