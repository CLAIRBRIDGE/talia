/* Clicking an action in the rail takes the canvas to it. */

import { focusRect, type Rect } from './camera';
import { edgeRuns, edgeTarget, keptEdges } from './diagram';
import { anchorAt, getState, select } from './store';

const POPOVER_ROOM = 336;
const POPOVER_ROOM_FROM = 700;

/** The action's arrows and the states at their ends, as drawn on the canvas. */
function drawnParts(name: string): Rect | null {
  const wanted = new Set([`action:${name}`]);
  const model = getState().model;
  for (const machine of model?.machines || []) {
    for (const edge of keptEdges(model, machine)) {
      if (!edgeRuns(edge, name)) continue;
      wanted.add(`action:${edge.action}`);
      wanted.add(`node:${machine.state}:${edge.from}`);
      wanted.add(`node:${machine.state}:${edgeTarget(edge)}`);
    }
  }
  const boxes = [...document.querySelectorAll<SVGElement>('#canvas [data-sel]')]
    .filter((element) => wanted.has(element.dataset.sel as string))
    .map((element) => element.getBoundingClientRect());
  if (!boxes.length) return null;
  return {
    left: Math.min(...boxes.map((box) => box.left)),
    right: Math.max(...boxes.map((box) => box.right)),
    top: Math.min(...boxes.map((box) => box.top)),
    bottom: Math.max(...boxes.map((box) => box.bottom)),
  };
}

/** Opens the action's details on its arrow, moving the canvas first if the arrow cannot be read where it is. A model
    that does not draw the action keeps them beside the row. */
export function openAction(name: string, row: Element): void {
  if (getState().views.some((v) => v.kind === 'overview')) {
    select({ kind: 'action', name });
    return;
  }
  const parts = drawnParts(name);
  if (!parts) {
    select({ kind: 'action', name }, row);
    return;
  }
  select({ kind: 'action', name });
  const width = document.getElementById('canvas')?.clientWidth ?? 0;
  focusRect(parts, width > POPOVER_ROOM_FROM ? POPOVER_ROOM : 0, () => {
    const moved = drawnParts(name);
    if (moved) anchorAt(moved);
  });
}
