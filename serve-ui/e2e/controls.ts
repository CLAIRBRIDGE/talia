import { expect, type Locator, type Page } from '@playwright/test';

// Exercise actual sequential focus navigation without assigning focus to the destination.
export async function tabTo(target: Locator, key: 'Tab' | 'Shift+Tab' = 'Tab') {
  await expect(target).toBeAttached();
  const page = target.page();
  const stops = await page.locator('button, input, select, a[href], [tabindex], textarea').count();
  for (let n = 0; n <= stops; n++) {
    await page.keyboard.press(key);
    if (await target.and(page.locator(':focus')).count()) return;
  }
  await expect(target).toBeFocused();
}

export async function followEdge(source: Locator, edge: Locator, count: number) {
  await tabTo(source);
  for (let i = 0; i < count; i++) {
    await source.page().keyboard.press('ArrowRight');
    if (await edge.and(source.page().locator(':focus')).count()) return;
  }
  await expect(edge).toBeFocused();
}

export const camera = (page: Page) => page.locator('#cam').getAttribute('transform');
export async function settle(page: Page) {
  // Camera glides are driven by animation frames, not CSS transitions.
  await expect
    .poll(() =>
      page.locator('#cam').evaluate(async (el) => {
        const sample = () =>
          new Promise<string | null>((resolve) =>
            requestAnimationFrame(() => resolve(el.getAttribute('transform'))),
          );
        const first = await sample();
        return !!first && first === (await sample()) && first === (await sample());
      }),
    )
    .toBe(true);
}

// An SVG curve's bounding box center can miss its stroke. Verify what actually receives the pointer.
export async function edgePoint(edge: Locator) {
  await settle(edge.page());
  return edge.evaluate((el) => {
    const line = el.querySelector('path');
    if (!line) throw new Error('Missing SVG edge path');
    const matrix = line.getScreenCTM();
    if (!matrix) throw new Error('Edge has no screen transform');
    const length = line.getTotalLength();
    for (const fraction of [0.5, 0.25, 0.75, 0.1, 0.9]) {
      const { x, y } = line.getPointAtLength(length * fraction).matrixTransform(matrix);
      if (el.contains(document.elementFromPoint(x, y))) return { x, y };
    }
    throw new Error(`No reachable point on ${el.getAttribute('aria-label')}`);
  });
}

// Playwright's touchscreen API can only tap. The canvas needs a real drag with touch-action applied.
export async function dragCanvas(page: Page) {
  const input = await page.context().newCDPSession(page);
  try {
    await input.send('Input.dispatchTouchEvent', {
      type: 'touchStart',
      touchPoints: [{ x: 180, y: 320, id: 1 }],
    });
    await input.send('Input.dispatchTouchEvent', {
      type: 'touchMove',
      touchPoints: [{ x: 180, y: 220, id: 1 }],
    });
    await input.send('Input.dispatchTouchEvent', { type: 'touchEnd', touchPoints: [] });
  } finally {
    await input.detach();
  }
}
