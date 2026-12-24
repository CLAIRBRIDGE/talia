// A standalone Workbench for a saved check. Each frame owns its React root,
// camera and store. All filtering, rendering and playback remain native.
import './main';
import { focusRegion, resetCamera } from './camera';
import { matchingRows } from './decision';
import { embedded } from './mode';
import { type Recording, recordedSteps, type Walks } from './recording';
import { currentDecision, store } from './store';
import { addRun } from './store/checks';
import { applyModel } from './store/model';
import { setStepSource } from './store/stepping';
import { update } from './store/update';

const root = document.documentElement;
root.classList.toggle('embedded', embedded);

function notify() {
  window.frameElement?.dispatchEvent(new Event('workbench-update'));
}

async function read<T>(file: string): Promise<T> {
  const result = await fetch(file);
  if (!result.ok) throw new Error(`Unable to load ${file}`);
  return result.json();
}

async function openExample() {
  const name = root.dataset.recorded === 'orders' ? 'orders' : 'ci';
  const { payload, layouts, report, graph } = await read<Recording>(`./${name}.json`);
  setStepSource(recordedSteps(() => read<Walks>(`./${name}-steps.json`)));
  await applyModel(payload, async (input) => layouts[input]);
  if (embedded) {
    update({
      views: store
        .getState()
        .views.map((view) => (view.kind === 'overview' ? { ...view, full: true } : view)),
    });
    resetCamera();
  }
  addRun(report, report.selection?.scenario?.length === 1 ? report.selection.scenario[0] : '');
  // Standalone Add view can ask for the check's state graph, including
  // Talia's reason for omitting it on large or multi-scenario runs.
  const { reportId } = store.getState();
  if (typeof reportId === 'number') update({ stateGraphs: { [reportId]: graph } });
  const flow = currentDecision(store.getState());
  if (flow) {
    const fields = flow.stages.flatMap((stage) => stage.dimensions);
    const event = fields.find((f) => f.name === 'event');
    const cls = fields.find((f) => f.name === 'cls');
    const job = fields.find((f) => f.name === 'job');
    if (!event || !cls || !job) throw Error('Missing CI decision fields');
    if (embedded) {
      const linux = job.labels.map((label) => label.split(' + ').includes('linux_checked'));
      store.subscribe((next, prev) => {
        if (next.decisionPins === prev.decisionPins) return;
        const rows = matchingRows(flow, next.decisionPins);
        root.dataset.checked = String(rows.filter((row) => linux[job.codes[row]]).length);
        root.dataset.total = String(rows.length);
        notify();
      });
      window.frameElement?.addEventListener('workbench-pin', (e) => {
        const pin = cls.labels.indexOf((e as CustomEvent<string>).detail);
        if (pin >= 0) update({ decisionPins: new Map(store.getState().decisionPins).set(cls, pin) });
      });
    }
    update({
      decisionPins: new Map([
        [event, event.labels.indexOf('PrSameRepo')],
        [cls, cls.labels.indexOf('Engine')],
      ]),
    });
    if (!embedded && innerWidth < 1280)
      requestAnimationFrame(() => requestAnimationFrame(() => focusRegion('decision')));
  }
  if (embedded)
    requestAnimationFrame(() =>
      requestAnimationFrame(() => {
        root.dataset.workbenchReady = 'true';
        notify();
      }),
    );
}

// Both the embedded figure and the standalone example use the dark paper.
for (const sheet of document.styleSheets) {
  for (const rule of sheet.cssRules) {
    if (rule instanceof CSSMediaRule && rule.conditionText.includes('prefers-color-scheme: dark'))
      rule.media.mediaText = 'all';
  }
}
if (embedded) {
  // Keep native Fit in charge. Let the browser scroll and zoom the paper,
  // while clicks, hover, keyboard selection and playback reach the diagram.
  const keepFit = (event: Event) => {
    if (event.target instanceof Element && event.target.closest('#world')) event.stopPropagation();
  };
  window.addEventListener('wheel', keepFit, { capture: true, passive: true });
  window.addEventListener('pointerdown', keepFit, true);
  window.addEventListener(
    'keydown',
    (event) => {
      if (
        /^[1-7f+=-]$/.test(event.key) &&
        !(event.target instanceof Element && event.target.closest('input, select, textarea'))
      )
        event.stopPropagation();
    },
    true,
  );
}
void openExample();
