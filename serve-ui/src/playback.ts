import { useEffect } from 'react';
import { currentPath, getState, goToStep, stepIndex, useApp } from './store';
import { exampleWalk } from './store/stepping';
import { update } from './store/update';

export async function setPlayback(play: boolean) {
  const s = getState();
  const length = currentPath(s).length;
  if (!play && s.loadingExample) update({ loadingExample: false });
  if (play && !length) {
    const error = await exampleWalk();
    if (error) return error;
    if (!getState().walk?.example) return 'Example cancelled.';
    update({ playing: true });
    return;
  }
  if (play && length < 2) return 'Select a trace or record at least one step first.';
  if (play && stepIndex(s) === length - 1) await goToStep(0);
  if (
    play &&
    (getState().reportId !== s.reportId || getState().gen !== s.gen || getState().jobIndex !== s.jobIndex)
  )
    return 'The selected path changed.';
  update({ playing: play });
}

/** Play only recorded steps. Choosing a new transition remains an explicit action. */
export function Playback() {
  const playing = useApp((s) => s.playing);
  const path = useApp(currentPath);
  const index = useApp(stepIndex);
  useEffect(() => {
    if (!playing) return;
    if (index >= path.length - 1) {
      update({ playing: false });
      return;
    }
    const timer = setTimeout(async () => {
      await goToStep(index + 1, true);
      if (getState().playing && stepIndex(getState()) === index) update({ playing: false });
    }, 1000);
    return () => clearTimeout(timer);
  }, [playing, index, path]);
  return null;
}
