import { readFile } from 'node:fs/promises';
import { type BrowserContextOptions, expect, type Locator, type Page } from '@playwright/test';
import { camera, dragCanvas, edgePoint, followEdge, settle, tabTo } from './controls';
import { type Open, test } from './fixtures';

const phoneDevice = { isMobile: true, deviceScaleFactor: 2, hasTouch: true };
const phoneSize = { width: 390, height: 844 };
const desktop = { viewport: { width: 1440, height: 900 } };
const mobile = { ...phoneDevice, viewport: phoneSize };
const rect = (locator: Locator) =>
  locator.evaluate((el) => {
    const { left, right, top, bottom, width } = el.getBoundingClientRect();
    return { left, right, top, bottom, width };
  });
const region = (page: Page, name: string) => page.locator(`[data-region="${name}"]`);
async function addView(page: Page, name: string) {
  await page.getByRole('button', { name: 'Add view' }).click();
  await page.getByRole('option', { name, exact: true }).click();
}

test('the page works with no secure context: it boots, checks, walks by hand and copies', async ({
  open,
}) => {
  const page = await open('diehard');
  await expect(page.locator('#app')).not.toBeEmpty();
  expect(
    await page.evaluate(() => [isSecureContext, typeof crypto.randomUUID, typeof navigator.clipboard]),
  ).toEqual([false, 'undefined', 'undefined']);
  await expect(page.locator('#steps .step')).toHaveCount(7);
  await page.locator('#run').click();
  await expect(page.locator('#runs')).toContainText('#2');
  await page.locator('#walk-from').click();
  await expect(page.locator('#start-step')).toHaveText(/^Next step/);
  await page.locator('#start-step').click();
  await expect(page.locator('#steps .step')).toHaveCount(8);

  await page.evaluate(() =>
    document.addEventListener(
      'copy',
      (event) => {
        const area = event.target as HTMLTextAreaElement;
        document.body.dataset.copied = area.value.slice(area.selectionStart, area.selectionEnd);
      },
      true,
    ),
  );
  await page.locator('.trace-card .source-ref').click();
  await expect(page.locator('.trace-card .source-said')).toHaveText('Copied');
  await expect(page.locator('body')).toHaveAttribute('data-copied', 'model.tal:61');
  await page.locator('.output-toggle').click();
  await page.locator('.output-copy').click();
  await expect(page.locator('.output-copy')).toHaveText('Copied');
  await expect(page.locator('body')).toHaveAttribute('data-copied', /^model\.tal, spec main:/);
});

/** A page with a checked model of several scenarios, the first check open so that its explanation shows. */
async function checkedModel(open: Open): Promise<Page> {
  const page = await open('multi');
  const rows = page.locator('#checks .row');
  await expect(rows).toHaveCount(4);
  await rows.nth(0).click();
  await expect(page.locator('.check-text')).toContainText('Every state variable');
  await expect(page.locator('.trace-card .source-ref')).toBeVisible();
  return page;
}

const selected = (page: Page) => page.evaluate(() => String(getSelection()));

test('a select-all takes what a person copies and none of the controls', async ({ open }) => {
  const page = await checkedModel(open);
  await page.keyboard.press('Control+a');
  const byKeys = await selected(page);
  await page.evaluate(() => getSelection()?.removeAllRanges());
  await page.evaluate(() => document.execCommand('selectAll'));
  const byCommand = await selected(page);
  for (const text of [byKeys, byCommand]) {
    for (const kept of [
      'one_sale',
      'large',
      'Every state variable stays inside its declared type',
      '33 states, 24 transitions',
    ]) {
      expect(text).toContain(kept);
    }
    expect(text).toMatch(/tickets\.tal:\d+/);
    for (const left of [
      'Run check',
      'Next step',
      'From start',
      'Walk from here',
      'Horizontal',
      'Vertical',
      'Fit',
      'Add view',
      'Watching for saves',
      'Output',
      'Select a state',
      'checks failed',
    ]) {
      expect(text).not.toContain(left);
    }
    const lines = text.split('\n').map((line) => line.trim());
    for (const left of [
      'Model',
      'Scenario',
      'Runs',
      'Checks',
      'Actions',
      'Check',
      'Warnings',
      'Details',
      'R',
      'S',
      'O',
      'F',
      '✓',
      '×',
      '←',
      '−',
      '+',
    ]) {
      expect(lines).not.toContain(left);
    }
  }
});

test('a drag or a double-click on a control selects nothing, and a drag on a name selects only the name', async ({
  open,
}) => {
  const page = await checkedModel(open);
  const box = (selector: string) =>
    page.locator(selector).evaluate((el) => {
      const r = el.getBoundingClientRect();
      return { left: r.left, right: r.right, y: r.top + r.height / 2 };
    });
  const drag = async (from: { x: number; y: number }, to: { x: number; y: number }) => {
    await page.evaluate(() => getSelection()?.removeAllRanges());
    await page.mouse.move(from.x, from.y);
    await page.mouse.down();
    await page.mouse.move(to.x, to.y, { steps: 2 });
    await page.mouse.up();
    return selected(page);
  };
  const heading = await page.locator('#checks').evaluate((el) => {
    if (!el.previousElementSibling) throw new Error('No checks heading');
    const r = el.previousElementSibling.getBoundingClientRect();
    return { x: r.left + 4, y: r.top + r.height / 2 };
  });
  const name = await box('#checks .check:nth-child(2) .row-text b');
  expect(await drag(heading, { x: name.right - 2, y: name.y })).toBe('');
  const inName = await drag({ x: name.left + 1, y: name.y }, { x: name.right - 1, y: name.y });
  expect(inName.length).toBeGreaterThan(0);
  expect('one_sale').toContain(inName);
  const run = await box('#run');
  await drag({ x: run.left + 6, y: run.y }, { x: run.right - 6, y: run.y });
  expect(await selected(page)).toBe('');
  await page.evaluate(() => getSelection()?.removeAllRanges());
  await page.mouse.dblclick(run.left + 30, run.y);
  expect(await selected(page)).toBe('');
});

/** What the page drew for a model: the arrow groups, and for each drawn path (arrows and start arrows) a fault of its
    shape, if any: a run that is not level or upright, a corner that is not a quarter arc, an arrow head off its end. */
function drawing() {
  const faults = [];
  const near = (a: number, b: number) => Math.abs(a - b) < 0.02;
  const axis = (p: number[], q: number[]) => (near(p[0], q[0]) ? 'v' : near(p[1], q[1]) ? 'h' : null);
  const paths = [...document.querySelectorAll('svg path.edge')].filter(
    (p) => !p.classList.contains('edge-hit'),
  );
  for (const [n, path] of paths.entries()) {
    const d = path.getAttribute('d') ?? '';
    let at: number[] | null = null;
    let last = null;
    for (const [, c, args] of d.matchAll(/([A-Za-z])([^A-Za-z]*)/g)) {
      const v = (args.match(/-?[\d.]+/g) ?? []).map(Number);
      if (c === 'M') at = [v[0], v[1]];
      else if (!at) throw new Error('Missing path origin');
      else if (c === 'L') {
        const to = [v[0], v[1]];
        if (!axis(at, to)) faults.push(`path ${n}: a slanted run ${at} to ${to}`);
        if (!near(at[0], to[0]) || !near(at[1], to[1])) last = [at, to];
        at = to;
      } else if (c === 'Q') {
        const [k, to] = [
          [v[0], v[1]],
          [v[2], v[3]],
        ];
        const [a1, a2] = [axis(at, k), axis(k, to)];
        const [l1, l2] = [Math.hypot(k[0] - at[0], k[1] - at[1]), Math.hypot(to[0] - k[0], to[1] - k[1])];
        if (!a1 || !a2 || a1 === a2 || Math.abs(l1 - l2) > 0.03)
          faults.push(`path ${n}: a corner that is not a quarter arc at ${k}`);
        at = to;
      } else faults.push(`path ${n}: a piece ${c}`);
    }
    const head = path.nextElementSibling;
    if (!at || !head || head.tagName !== 'polygon' || !last) {
      faults.push(`path ${n}: no arrow head after it`);
      continue;
    }
    const h = (head.getAttribute('points') ?? '')
      .trim()
      .split(/\s+/)
      .map((p) => p.split(',').map(Number));
    const base = [(h[1][0] + h[2][0]) / 2, (h[1][1] + h[2][1]) / 2];
    const [dx, dy] = [h[0][0] - base[0], h[0][1] - base[1]];
    const [rx, ry] = [last[1][0] - last[0][0], last[1][1] - last[0][1]];
    const along = (dx * rx + dy * ry) / (Math.hypot(dx, dy) * Math.hypot(rx, ry));
    if (!near(h[0][0], at[0]) || !near(h[0][1], at[1]) || along < 0.999)
      faults.push(`path ${n}: its head does not point along its last run`);
  }
  return {
    arrows: document.querySelectorAll('svg g.arrow').length,
    returns: document.querySelectorAll('svg g.arrow path.edge.back').length,
    paths: paths.length,
    faults,
  };
}

test('the diagram is drawn in level and upright runs with corner arcs, and an answer of another version is refused', async ({
  open,
}) => {
  const recorded = JSON.parse(await readFile('fixtures/loops.model.json', 'utf8'));
  const edges = recorded.model.machines[0].edges as {
    from: string;
    to: { name: string };
  }[];
  expect(edges.some((e) => e.from === e.to.name)).toBe(true);
  const page = await open('loops');
  await expect(page.locator('svg g.arrow')).not.toHaveCount(0);
  const drawn = await page.evaluate(drawing);
  expect(drawn.faults).toEqual([]);
  expect(drawn.arrows).toBe(edges.length);
  expect(drawn.returns).toBeGreaterThan(0);
  expect(drawn.paths).toBeGreaterThan(edges.length);
  const refused = await open('loops', {}, async (page) => {
    await page.route('**/api/layout', (route) =>
      route.fulfill({ contentType: 'text/plain', body: 'size 3000 1200 0 1\n' }),
    );
  });
  await expect(refused.locator('body')).toContainText(
    'Cannot draw the diagrams: the layout engine answered in another version (version 1)',
  );
  await expect(refused.locator('svg g.arrow')).toHaveCount(0);
});

test('a model with no grid still shows Add view and opens the Claims sheet', async ({ open }) => {
  const page = await open('loops');
  await expect(page.locator('svg g.arrow')).not.toHaveCount(0);
  await expect(region(page, 'states')).toHaveCount(0);
  await addView(page, 'Claims');
  await expect(region(page, 'claims')).toBeVisible();
});

test('Add view Claims, Output pane, and 390px phone layout keep drawings inside the canvas with no errors', async ({
  open,
}) => {
  const page = await open('tickets', phoneDevice);
  await expect(page.locator('#checks .row')).toHaveCount(2);
  await addView(page, 'Claims');
  await expect(region(page, 'claims')).toBeVisible();
  await page.locator('.output-toggle').click();
  await expect(page.locator('#output .output-copy')).toBeVisible();
  await page.locator('.output-close').click();
  await expect(page.locator('#output')).toHaveCount(0);
  await page.setViewportSize(phoneSize);
  await settle(page);
  const c = await rect(page.locator('#canvas'));
  const d = await rect(region(page, 'machines'));
  expect(d.width).toBeGreaterThan(0);
  expect(d.left).toBeGreaterThanOrEqual(c.left - 8);
  expect(d.right).toBeLessThanOrEqual(c.right + 8);
});

test('Add view Refinement renders full, failing, counts, multi-clause, and omitted recorded answers', async ({
  open,
  dev,
}) => {
  const openRefinement = async (caseName: string, options?: BrowserContextOptions) => {
    const page = await open(`ref_${caseName}`, options);
    await expect(region(page, 'refinement')).toBeVisible();
    await expect(page.locator('#runs')).toContainText('#1');
    return page;
  };
  const sheet = (page: Page) => region(page, 'refinement');

  const holds = await openRefinement('holds');
  await expect(sheet(holds)).toContainText('Mapped states reached');
  await expect(sheet(holds)).toContainText('7 states, 3 groups');
  await expect(sheet(holds)).toContainText('Some(1)');
  await holds.locator('[data-remove-view]').click();
  await expect(sheet(holds)).toHaveCount(0);
  await addView(holds, 'Refinement');
  await expect(sheet(holds)).toContainText('Mapped states reached');

  const fails = await openRefinement('fails');
  const ref = sheet(fails);
  await expect(ref).toContainText('not a reference step');
  const label = ref.locator('[data-ref-label]').filter({ hasText: 'acquire, renew' });
  const arrow = ref.locator('[data-ref-edge="int:5->2"]');
  await expect(label).toHaveAttribute('data-ref-label', 'int:5->2');
  await tabTo(label, 'Shift+Tab');
  await expect(arrow).toHaveAttribute('data-lit', '1');
  await expect(ref.locator('[data-ref-edge][data-lit="1"]')).toHaveCount(1);
  await expect(ref).toContainText('acquire, renew (internal in Some(2))');
  await followEdge(ref.locator('[data-ref-state="5"]'), arrow, await ref.locator('[data-ref-edge]').count());
  await expect(label).toHaveAttribute('data-lit', '1');
  await expect(arrow).toHaveCSS('outline-style', 'none');
  await fails.keyboard.press('Escape');

  await expect(sheet(await openRefinement('counts_form'))).toContainText('Counts view');
  const multi = sheet(await openRefinement('second_clause'));
  await expect(multi).toContainText('spec_lock.main');
  await expect(multi).toContainText('naive_lock.main');
  await expect(sheet(await openRefinement('omitted_symmetric'))).toContainText('symmetric');
  const err = sheet(await openRefinement('error_form'));
  await expect(err).toContainText('step check error');
  await expect(err).toContainText('division requires a positive divisor');

  const specs = await openRefinement('omitted_specs');
  await expect(sheet(specs)).toContainText('Check spec_lock.main alone');
  await expect(specs.locator('#checks .row').filter({ hasText: 'types and ranges' })).toHaveCount(2);
  await specs.getByRole('button', { name: 'Check spec_lock.main alone' }).click();
  await expect(sheet(specs)).toContainText('6 states, 3 groups');

  const touch = await openRefinement('holds', phoneDevice);
  await expect(sheet(touch)).toContainText('Mapped states reached');
  await touch.setViewportSize(phoneSize);
  await expect(touch.locator('#canvas')).toHaveCSS('touch-action', 'none');
  await settle(touch);
  const panY = () =>
    touch.locator('#cam').evaluate((el: SVGGElement) => el.transform.baseVal.getItem(0).matrix.f);
  const beforeY = await panY();
  const scroll = await touch.evaluate(() => window.scrollY);
  await dragCanvas(touch);
  await expect.poll(panY).toBeLessThan(beforeY - 40);
  expect(await touch.evaluate(() => window.scrollY)).toBe(scroll);

  // 9. Real SSE file-save path (event: model followed by event: preview): no verdict mark stands beside new maps text
  const savePage = await openRefinement('holds');
  const title = sheet(savePage).locator('.m-title').nth(0);
  await expect(title).toContainText('holds');
  const updatedModel = {
    protocol: 'talia-serve-v1',
    sources: ['lease_lock.tal'],
    scenarios: ['main'],
    refines: [
      {
        indexed: false,
        instance: 'spec_lock',
        job: 'spec_lock.main',
        maps: [{ state: 'owner', text: 'if ttl > 1 { holder } else { None }' }],
        reference: 'spec_lock.main',
        spec: 'main',
      },
    ],
    model: {
      format: 'talia-view-v1',
      files: ['lease_lock.tal'],
      machines: [],
      actions: [],
      properties: [],
      state: [],
    },
    diagnostics: [],
  };
  const push = async (event: string, payload: unknown) => {
    const response = await savePage.request.post(`http://127.0.0.1:${dev}/__push`, {
      data: `event: ${event}\ndata: ${JSON.stringify(payload)}\n\n`,
    });
    await expect(response).toBeOK();
  };
  await push('model', updatedModel);
  await expect(sheet(savePage)).toContainText('ttl > 1');
  await expect(title).not.toContainText(/holds|✓/);
  const staleChrome = await savePage.evaluate(() => ({
    verdictStale: document.querySelector('#verdict')?.getAttribute('data-stale') ?? null,
    verdictText: document.querySelector('#verdict')?.textContent ?? '',
    verdictActiveTone: document.querySelectorAll('#verdict .ok, #verdict .bad').length,
    checksStale: document.querySelector('#checks')?.getAttribute('data-stale') ?? null,
    checksActiveMarks: document.querySelectorAll('#checks .mark-ok, #checks .mark-bad').length,
    traceStale: document.querySelector('.trace-card .result')?.getAttribute('data-stale') ?? null,
    traceText: document.querySelector('.trace-card .result-line')?.textContent ?? '',
    traceActiveTone: document.querySelectorAll('.trace-card .ok-text, .trace-card .bad-text').length,
  }));
  expect(staleChrome.verdictStale).toBe('1');
  expect(staleChrome.verdictText).toContain('Model changed');
  expect(staleChrome.verdictActiveTone).toBe(0);
  expect(staleChrome.checksStale).toBe('1');
  expect(staleChrome.checksActiveMarks).toBe(0);
  expect(staleChrome.traceStale).toBe('1');
  expect(staleChrome.traceText).toContain('model changed');
  expect(staleChrome.traceActiveTone).toBe(0);

  // Server immediately follows a save with a bounded preview SSE event whose job says Holds.
  const previewReport = {
    protocol: 'talia-serve-v1',
    jobs: [
      {
        property: '<structural>',
        scenario: 'main',
        spec: 'main',
        expected: 'Holds',
        actual: 'Holds',
        matched: true,
      },
      {
        property: 'spec_lock.main',
        scenario: 'main',
        spec: 'main',
        expected: 'Holds',
        actual: 'Holds',
        matched: true,
      },
    ],
  };
  await push('preview', previewReport);
  await expect(sheet(savePage)).toContainText('This view needs a full check');
  await expect(title).not.toContainText(/holds|✓/);
});

test('State graph renders observed graph, trace with null exit, lasso, reduced, and omitted recorded answers', async ({
  open,
}) => {
  const openGraph = async (caseName: string, autoOpens = true) => {
    const page = await open(`graph_${caseName}`, caseName === 'holds' ? phoneDevice : {});
    await expect(page.locator('#runs')).toContainText('#1');
    const graph = region(page, 'graph');
    if (!autoOpens) {
      await expect(graph).toHaveCount(0);
      await addView(page, 'State graph');
    }
    await expect(graph).toBeVisible();
    return page;
  };
  const holds = await openGraph('holds');
  const graph = region(holds, 'graph');
  await expect(graph).toContainText('7 states, 18 edges (16 arrows: actions of one pair merged)');
  const edge = graph.locator('[data-sg-edge="0->1"]');
  const state = graph.locator('[data-sg-state="0"]');
  await expect(edge).toHaveAttribute('aria-label', /,/);
  const edges = graph.locator('[data-sg-edge]');
  const states = graph.locator('[data-sg-state]');
  expect(
    await edges.evaluateAll((els) => [...new Set(els.map((el) => el.getAttribute('tabindex')))]),
  ).toEqual(['-1']);
  expect(
    await states.evaluateAll((els) => [...new Set(els.map((el) => el.getAttribute('tabindex')))]),
  ).toEqual(['0']);

  await followEdge(state, edge, await edges.count());
  await holds.keyboard.press('Enter');
  await expect(edge).toHaveAttribute('aria-pressed', 'true');
  const edgeFocusState = await graph.evaluate((g) => {
    const litEdges = [...g.querySelectorAll('[data-sg-edge][data-lit="1"]')].length;
    const litStates = [...g.querySelectorAll('[data-sg-state][data-lit="1"]')].length;
    const readout = g.textContent || '';
    // Verify boxes appear AFTER edges in DOM paint order so a box click never hits an edge behind it.
    const edges = [...g.querySelectorAll('[data-sg-edge]')];
    const states = [...g.querySelectorAll('[data-sg-state]')];
    const lastEdge = edges[edges.length - 1];
    const firstState = states[0];
    const boxAboveEdge = Boolean(
      lastEdge &&
        firstState &&
        lastEdge.compareDocumentPosition(firstState) & Node.DOCUMENT_POSITION_FOLLOWING,
    );
    return { litEdges, litStates, readout, boxAboveEdge };
  });
  expect(edgeFocusState.litEdges).toBe(1);
  expect(edgeFocusState.litStates).toBeLessThanOrEqual(2);
  expect(edgeFocusState.litStates).toBeGreaterThanOrEqual(1);
  expect(edgeFocusState.readout).toContain('holder=');
  expect(edgeFocusState.readout).toContain('→');
  expect(edgeFocusState.boxAboveEdge).toBe(true);
  await state.click();
  await expect(state).toHaveAttribute('aria-pressed', 'true');
  await expect(edge).toHaveAttribute('aria-pressed', 'false');
  await expect(state).toBeFocused();
  await holds.keyboard.press('ArrowRight');
  await expect(graph.locator('[data-sg-edge]:focus')).toHaveAttribute('data-sg-edge', /^0->/);

  async function pin() {
    const p = await edgePoint(edge);
    await holds.mouse.move(p.x, p.y);
    await expect(graph.locator('[data-sg-edge][data-lit="1"]')).toHaveCount(1);
    await expect(edge).toHaveAttribute('data-lit', '1');
    await holds.mouse.click(p.x, p.y);
    await expect(edge).toHaveAttribute('aria-pressed', 'true');
  }
  await pin();
  await holds.keyboard.press('Escape');
  await expect(edge).toHaveAttribute('aria-pressed', 'false');
  await pin();
  const world = holds.locator('#world');
  const blank = await world.evaluate((el) => {
    const { x, y, width, height } = el.getBoundingClientRect();
    for (let top = 12; top < height; top += 12)
      if (document.elementFromPoint(x + width / 2, y + top) === el) return { x: width / 2, y: top };
    throw new Error('No bare canvas at center');
  });
  await world.click({ position: blank });
  await expect(edge).toHaveAttribute('aria-pressed', 'false');

  await holds.locator('#run').click();
  await expect(graph.locator('[data-sg-run="2"] [data-sg-edge="0->1"]')).toBeVisible();
  await pin();
  await holds.locator('.rail-tab').filter({ hasText: 'Runs' }).click();
  await expect(edge).toHaveAttribute('aria-pressed', 'true');
  await expect(holds.locator('#runs .row').nth(1)).toBeVisible();
  await holds.locator('#runs .row').filter({ hasText: '#1' }).click();
  await expect(graph.locator('[data-sg-run="1"]')).toBeVisible();
  await expect(graph.locator('[data-sg-edge][aria-pressed="true"]')).toHaveCount(0);

  await holds.setViewportSize(phoneSize);
  await expect(holds.locator('.phone-readout')).toHaveAttribute('data-empty', '1');
  const tap = await edgePoint(edge);
  const readout = holds.locator('.phone-readout');
  const measureReadout = () =>
    readout.evaluate((el) => {
      const world = document.querySelector('#world');
      const canvas = document.querySelector('#canvas');
      const cam = document.querySelector('#cam')?.getAttribute('transform');
      if (!world || !canvas || !cam) throw new Error('Missing canvas geometry');
      const r = el.getBoundingClientRect();
      return {
        text: el.textContent.trim(),
        top: Math.round(r.top),
        bottom: Math.round(r.bottom),
        readoutH: Math.round(r.height),
        worldH: Math.round(world.getBoundingClientRect().height),
        cam,
        canvasBottom: Math.round(canvas.getBoundingClientRect().bottom),
      };
    });
  const phoneBeforeTap = await measureReadout();
  await holds.touchscreen.tap(tap.x, tap.y);
  await expect(edge).toHaveAttribute('aria-pressed', 'true');
  await expect(holds.locator('.phone-readout')).toContainText('holder=');
  await settle(holds);
  const phoneReadoutCheck = await measureReadout();
  expect(phoneReadoutCheck.text).toContain('→');
  expect(phoneReadoutCheck.top).toBeGreaterThanOrEqual(0);
  expect(phoneReadoutCheck.bottom).toBeLessThanOrEqual(phoneReadoutCheck.canvasBottom + 1);
  expect(phoneReadoutCheck.readoutH).toBe(phoneBeforeTap.readoutH);
  expect(phoneReadoutCheck.worldH).toBe(phoneBeforeTap.worldH);
  expect(phoneReadoutCheck.cam).toBe(phoneBeforeTap.cam);

  const bug = region(await openGraph('bug_with_trace'), 'graph');
  await expect(bug).toContainText('Labels of 15 of 18 arrows are hidden');
  await expect(bug).not.toContainText('not in graph');
  await expect(region(await openGraph('step_invariant'), 'graph')).toContainText('5 states, 4 edges');
  await expect(region(await openGraph('step_to_a_stopped_state'), 'graph')).toContainText(
    'x=6 (not in graph)',
  );
  await expect(region(await openGraph('lasso'), 'graph')).toContainText('lasso repeats from step 3');
  const sym = await openGraph('reduced_symmetric');
  await expect(region(sym, 'graph')).toContainText('one state of each symmetric group');
  const arrow = region(sym, 'graph').locator('[data-sg-edge]').nth(0);
  const key = await arrow.getAttribute('data-sg-edge');
  const point = await edgePoint(arrow);
  await sym.mouse.move(point.x, point.y);
  await expect(region(sym, 'graph').locator('[data-sg-edge][data-lit="1"]')).toHaveCount(1);
  await sym.mouse.click(point.x, point.y);
  await expect(region(sym, 'graph').locator(`[data-sg-edge="${key}"]`)).toHaveAttribute(
    'aria-pressed',
    'true',
  );
  await expect(region(sym, 'graph')).toContainText('each state stands for a symmetric group');
  await expect(region(await openGraph('omitted_too_large', false), 'graph')).toContainText('6.4 MB');
});

test('Fallback tags and Bool machines render recorded view-tags models with source-code disclosure', async ({
  open,
}) => {
  const lease = region(await open('view_lease_lock'), 'machines');
  for (const label of ['Option(Int)', 'holder', 'by tag', 'None', 'Some', 'may never run'])
    await expect(lease).toContainText(label);
  const bool = region(await open('view_bool_flag'), 'machines');
  await expect(bool.locator('.m-title')).toHaveText(['busy']);
  for (const label of ['Bool', 'False', 'True', '= !busy', '= ready', 'may never run'])
    await expect(bool).toContainText(label);
  const slots = region(await open('view_slots'), 'machines');
  for (const label of [
    'slot[rooms]',
    'Slot',
    'by tag',
    'one for each of 3 keys',
    'Free',
    'Held',
    'may never run',
  ])
    await expect(slots).toContainText(label);
});

test('Tags machine highlights active constructor tag across trace steps and can be closed and re-opened', async ({
  open,
}) => {
  const page = await open('view_lease_lock_bug');
  const machines = region(page, 'machines');
  const some = machines.locator('[data-sel="node:holder:Some"]');
  const none = machines.locator('[data-sel="node:holder:None"]');
  const steps = page.locator('#steps .step');
  await expect(steps).toHaveCount(4);
  await expect(some).toHaveClass(/\bnow\b/);
  await expect(none).not.toHaveClass(/\bnow\b/);
  await steps.nth(0).click();
  await expect(none).toHaveClass(/\bnow\b/);
  await expect(some).not.toHaveClass(/\bnow\b/);
  await page.locator('[data-hide-machine="holder"]').click();
  await expect(machines).toHaveCount(0);
  await addView(page, 'Machine: holder');
  await expect(none).toHaveClass(/\bnow\b/);
});

test('Polish checks: computed-only Bool note, readable tcp note above first machine, Add view clear of #world, and phone single column', async ({
  open,
}) => {
  // 1. bool-flag disclosure names computed-only ready and sits above the busy machine title
  const boolFlag = await open('view_bool_flag');
  await expect(region(boolFlag, 'machines').locator('.machines-note')).toContainText(
    'Written only with computed values: ready.',
  );
  const noteRect = await rect(region(boolFlag, 'machines').locator('.machines-note'));
  const titleRect = await rect(region(boolFlag, 'machines').locator('.m-title').nth(0));
  expect(noteRect.top).toBeLessThan(titleRect.top);

  // 2. tcp at 1440x900: disclosure note renders above the first machine at >= 10 CSS px and stays capped at zoom >= 1
  const tcp = await open('tcp', desktop);
  await expect(region(tcp, 'machines').locator('.machines-note')).toBeVisible();
  await settle(tcp);
  const measureTcpNote = () =>
    tcp.evaluate(() => {
      const note = document.querySelector('[data-region="machines"] .machines-note');
      const noteG = document.querySelector('[data-machines-note]');
      const title = document.querySelector('[data-region="machines"] .m-title');
      const tf = document.querySelector('#cam')?.getAttribute('transform');
      if (!note || !title || !tf) throw new Error('Missing TCP camera or note');
      const scaleMatch = /scale\(([^)]+)\)/.exec(tf);
      const k = scaleMatch ? Number(scaleMatch[1]) : 1;
      const gtf = noteG?.getAttribute('transform') || '';
      const gMatch = /scale\(([^)]+)\)/.exec(gtf);
      const gk = gMatch ? Number(gMatch[1]) : 1;
      const fs = Number(note.getAttribute('font-size') || getComputedStyle(note).fontSize.replace('px', ''));
      return {
        cssPx: fs * k * gk,
        k,
        noteTop: note.getBoundingClientRect().top,
        firstTitleTop: title.getBoundingClientRect().top,
      };
    });
  const tcpInfo = await measureTcpNote();
  expect(tcpInfo.cssPx).toBeGreaterThanOrEqual(10);
  expect(tcpInfo.cssPx).toBeLessThanOrEqual(13.5);
  expect(tcpInfo.noteTop).toBeLessThan(tcpInfo.firstTitleTop);
  for (let i = 0; i < 5; i++) await tcp.getByRole('button', { name: 'Zoom in' }).click();
  await settle(tcp);
  const tcpZoomed = await measureTcpNote();
  expect(tcpZoomed.k).toBeGreaterThan(1);
  expect(tcpZoomed.cssPx).toBeLessThanOrEqual(13.5);
  const typeOk = await open('view_type_ok');
  const message = typeOk.locator('#message');
  await expect(message).toContainText('Written only with computed values: flag.');
  await expect(message).toContainText('Press Run check to draw reachable states.');
  await expect(message).not.toContainText('Open States');

  const graphPage = await open('graph_bug_with_trace', desktop);
  await expect(region(graphPage, 'graph')).toBeVisible();
  await expect(graphPage.locator('.add-grid')).toBeVisible();
  await settle(graphPage);
  const world = await rect(graphPage.locator('#world'));
  expect(world.bottom).toBeLessThanOrEqual((await rect(graphPage.locator('.add-grid'))).top);

  // 4. Phone (390x844): single column, note wraps inside 390 px, and bottom view-jump bar lists & pans to views without covering #world
  const phone = await open('tcp', mobile, async (page) => page.clock.install());
  await expect(region(phone, 'machines')).toBeVisible();
  await expect(region(phone, 'states')).toBeVisible();
  await expect(phone.locator('.phone-jump')).toBeVisible();
  await settle(phone);
  const phoneCheck = {
    regions: await phone.locator('[data-region]').evaluateAll((els) =>
      els.map((el) => {
        const matrix = (el as SVGGElement).transform.baseVal.getItem(0).matrix;
        return { x: matrix.e, y: matrix.f };
      }),
    ),
    noteRight: (await rect(region(phone, 'machines').locator('.machines-note'))).right,
    worldBottom: (await rect(phone.locator('#world'))).bottom,
    jumpTop: (await rect(phone.locator('.phone-jump'))).top,
    links: await phone.locator('.phone-jump-link').allTextContents(),
  };
  expect(phoneCheck.regions.length).toBeGreaterThanOrEqual(2);
  for (const r of phoneCheck.regions) expect(r.x).toBe(0);
  for (let i = 1; i < phoneCheck.regions.length; i++) {
    expect(phoneCheck.regions[i].y).toBeGreaterThan(phoneCheck.regions[i - 1].y);
  }
  expect(phoneCheck.noteRight).toBeLessThanOrEqual(390);
  expect(phoneCheck.worldBottom).toBeLessThanOrEqual(phoneCheck.jumpTop + 1);
  expect(phoneCheck.links).toEqual(['connstate[peers]', 'State grid']);
  await phone.locator('.phone-jump-link').filter({ hasText: 'State grid' }).tap();
  await settle(phone);
  const statesTop = (await rect(region(phone, 'states'))).top;
  expect(statesTop).toBeGreaterThanOrEqual(0);
  expect(statesTop).toBeLessThan(phoneCheck.jumpTop);

  const dhPage = await open('diehard', desktop);
  await dhPage.locator('#run').click();
  await expect(dhPage.getByRole('checkbox', { name: 'All 58 grid arrows', exact: true })).toBeVisible();
  const graph = region(dhPage, 'graph');
  await expect(graph).toContainText('16 states');
  await settle(dhPage);
  const dhBarCheck = await dhPage.evaluate(() => {
    const world = document.querySelector('#world');
    const bar = document.querySelector('#grid-tools');
    if (!world || !bar) throw new Error('Missing grid or toolbar');
    const worldRect = world.getBoundingClientRect();
    const barRect = bar.getBoundingClientRect();
    const overlaps = [];
    const clippedBottom = [];
    for (const el of document.querySelectorAll('[data-region="graph"] text')) {
      const r = el.getBoundingClientRect();
      if (r.width === 0 && r.height === 0) continue;
      if (r.bottom > worldRect.bottom + 0.5) clippedBottom.push(el.textContent.trim());
      const hit =
        r.left < barRect.right && r.right > barRect.left && r.top < barRect.bottom && r.bottom > barRect.top;
      if (hit) overlaps.push(el.textContent.trim());
    }
    return {
      worldBottom: Math.round(worldRect.bottom),
      barTop: Math.round(barRect.top),
      overlaps,
      clippedBottom,
    };
  });
  expect(dhBarCheck.worldBottom).toBeLessThanOrEqual(dhBarCheck.barTop);
  expect(dhBarCheck.overlaps).toEqual([]);
  expect(dhBarCheck.clippedBottom).toEqual([]);

  // Folding and unfolding cards refits the graph. Selection and hover must leave its fit intact.
  const left = () => graph.evaluate((el) => Math.round(el.getBoundingClientRect().left));
  const prior = await left();
  const cards = dhPage.locator('.cards .card');
  await expect(cards).toHaveCount(2);
  for (const card of await cards.all()) await card.locator('.card-fold').click();
  await expect(dhPage.locator('.cards .card.folded')).toHaveCount(2);
  await expect.poll(left).toBeGreaterThan(prior + 50);
  await settle(dhPage);
  const position = { x: await left(), cam: await camera(dhPage) };
  const stationary = async () => {
    await settle(dhPage);
    expect({ x: await left(), cam: await camera(dhPage) }).toEqual(position);
  };
  const key = await graph.locator('[data-sg-edge]').nth(0).getAttribute('data-sg-edge');
  const edge = graph.locator(`[data-sg-edge="${key}"]`);
  const point = await edgePoint(edge);
  await dhPage.mouse.move(point.x, point.y);
  await expect(graph.locator('[data-sg-edge][data-lit="1"]')).toHaveCount(1);
  await expect(edge).toHaveAttribute('data-lit', '1');
  await stationary();
  await dhPage.mouse.click(point.x, point.y);
  await expect(edge).toHaveAttribute('aria-pressed', 'true');
  await expect(graph.locator('[data-sg-edge][aria-pressed="true"]')).toHaveCount(1);
  await expect(edge).toHaveCSS('outline-style', 'none');
  await stationary();
  await dhPage.mouse.move(5, 5);
  await expect(edge).toBeFocused();
  await dhPage.keyboard.press('Escape');
  await expect(edge).toHaveAttribute('aria-pressed', 'false');
  await expect(graph.locator('[data-lit="0"]')).toHaveCount(0);
  await stationary();

  const state = graph.locator('[data-sg-state="0"]');
  await state.click();
  await expect(state).toHaveAttribute('aria-pressed', 'true');
  await stationary();

  await cards.nth(0).locator('.card-fold').click();
  await expect.poll(left).toBeLessThan(position.x - 50);
  const multiPhone = await open('two_phase', mobile);
  const jumps = multiPhone.locator('.phone-jump-link');
  await expect(jumps.nth(0)).toHaveText('rm_state[rms]');
  await expect(jumps.nth(1)).toHaveText('tm_state');

  for (const [name, view] of [
    ['Sequence chart', 'sequence'],
    ['Variable timeline', 'timeline'],
    ['Read and write matrix', 'matrix'],
  ]) {
    await settle(phone);
    await phone.getByRole('button', { name: 'Add view' }).tap();
    await phone.getByRole('option', { name, exact: true }).tap();
    await expect(phone.getByRole('option', { name, exact: true })).toHaveCount(0);
    await expect(region(phone, view)).toBeVisible();
    // The popover hides before its toggle event sets the 300 ms reopen guard.
    await expect(phone.getByRole('button', { name: 'Add view' })).toHaveAttribute('aria-expanded', 'false');
    await phone.clock.fastForward(301);
  }
  await expect(phone.locator('.phone-jump')).toHaveAttribute('data-more', 'right');
  await expect(phone.locator('.phone-jump-link')).toHaveText([
    'connstate[peers]',
    'State grid',
    'Sequence chart',
    'Timeline',
    'Matrix',
  ]);
});
