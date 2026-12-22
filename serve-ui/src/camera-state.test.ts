import { expect, test } from 'bun:test';
import { type CameraEvent, type CameraState, initialCamera, step } from './camera-state';

const after = (...events: CameraEvent[]): CameraState => events.reduce(step, initialCamera);
const at = { x: 10, y: 20, k: 1 };

test('a hand on the camera owns the view until the next fit', () => {
  expect(after({ type: 'hand' }).placedBy).toBe('hand');
  expect(after({ type: 'hand' }, { type: 'fit' }).placedBy).toBe('page');
});

test("moving a drawing by hand holds the camera for one render, and the view stays the hand's", () => {
  const held = after({ type: 'hold' });
  expect(held).toMatchObject({ holding: true, placedBy: 'hand' });
  expect(step(held, { type: 'kept' })).toMatchObject({ holding: false, placedBy: 'hand' });
});

test('a focus remembers the first place it left, and a restore forgets it', () => {
  const focused = after({ type: 'focus', from: at }, { type: 'focus', from: { x: 99, y: 99, k: 2 } });
  expect(focused.saved).toEqual(at);
  expect(step(focused, { type: 'restore' }).saved).toBeNull();
});

test('a hand on the camera forgets the place to go back to, and ends an arrangement', () => {
  const state = after({ type: 'focus', from: at }, { type: 'hand' });
  expect(state.saved).toBeNull();
  expect(after({ type: 'arrange' }, { type: 'hand' }).arranging).toBe(false);
});

test('a fit forgets the place to go back to, except while the drawings glide to a new arrangement', () => {
  expect(after({ type: 'focus', from: at }, { type: 'fit' }).saved).toBeNull();
  const gliding = after({ type: 'arrange' }, { type: 'focus', from: at }, { type: 'fit' });
  expect(gliding).toMatchObject({ arranging: true, saved: at, placedBy: 'page' });
});

test('a new arrangement glides until it arrives, and keeps who placed the view', () => {
  const gliding = after({ type: 'hand' }, { type: 'arrange' });
  expect(gliding).toMatchObject({ arranging: true, placedBy: 'hand', saved: null });
  expect(step(gliding, { type: 'arrived' }).arranging).toBe(false);
});

test('an event that changes nothing else leaves the other parts as they were', () => {
  const state = after({ type: 'hold' }, { type: 'focus', from: at }, { type: 'arrived' });
  expect(state).toEqual({ placedBy: 'hand', holding: true, arranging: false, saved: at });
});
