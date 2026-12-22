/* What the camera remembers between events, as one value. Each thing that can happen to the camera is a named event,
   and `step` gives the state after it. Where the camera is on screen is not here: that is set directly on every
   pointer event. */

export type Cam = { x: number; y: number; k: number };

export type CameraState = {
  /** Who placed the view last. A view placed by hand stays when the room changes; one placed by the page fits again. */
  placedBy: 'page' | 'hand';
  /** A hand is moving a drawing, so the next arrangement leaves the camera exactly where it is. */
  holding: boolean;
  /** The camera is gliding to a new arrangement of the drawings, and a fit meanwhile only gives the glide a new end. */
  arranging: boolean;
  /** Where the camera was before it went to a focused part. Null when there is nowhere to go back to. */
  saved: Cam | null;
};

export type CameraEvent =
  /** A hand zoomed or moved the camera. */
  | { type: 'hand' }
  /** A hand started to move a drawing. */
  | { type: 'hold' }
  /** The page fits a drawing in the room. */
  | { type: 'fit' }
  /** A render left the camera where it was. */
  | { type: 'kept' }
  /** The drawings have a new arrangement, and the camera starts to glide to it. */
  | { type: 'arrange' }
  /** The camera leaves `from` to make a part readable. */
  | { type: 'focus'; from: Cam }
  /** The camera goes back to where it was before the focus. */
  | { type: 'restore' }
  /** A glide reached its end. */
  | { type: 'arrived' };

export const initialCamera: CameraState = { placedBy: 'page', holding: false, arranging: false, saved: null };

export function step(state: CameraState, event: CameraEvent): CameraState {
  switch (event.type) {
    case 'hand':
      return { ...state, placedBy: 'hand', arranging: false, saved: null };
    case 'hold':
      return { ...state, placedBy: 'hand', holding: true };
    case 'fit':
      return state.arranging ? { ...state, placedBy: 'page' } : { ...state, placedBy: 'page', saved: null };
    case 'kept':
      return { ...state, holding: false };
    case 'arrange':
      return { ...state, arranging: true, saved: null };
    case 'focus':
      return { ...state, saved: state.saved ?? { ...event.from } };
    case 'restore':
      return { ...state, saved: null };
    case 'arrived':
      return { ...state, arranging: false };
  }
}
