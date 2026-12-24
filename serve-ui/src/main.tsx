import { type ReactNode, useEffect } from 'react';
import { createRoot } from 'react-dom/client';
import { useShallow } from 'zustand/react/shallow';
import { fitCamera, focusRegion, zoomBy } from './camera';
import { Canvas } from './components/Canvas';
import { Cards } from './components/Cards';
import { Popover } from './components/Popover';
import { focusRailFilter } from './components/Rail';
import { Toolbar } from './components/Toolbar';
import { installHover } from './hover';
import { recorded } from './mode';
import { Playback, setPlayback } from './playback';
import {
  connectEvents,
  currentIndex,
  currentPath,
  currentReport,
  getState,
  goToStep,
  loadKept,
  loadModel,
  pressStep,
  runCheck,
  select,
  setIsolate,
  setOutput,
  store,
  togglePanel,
  useApp,
  viewReportFields,
} from './store';
import { onViewCommand, reportUse, reportViews } from './views';
import './styles/tokens.css';
import './styles/shell.css';
import './styles/rail.css';
import './styles/menu.css';
import './styles/toolbar.css';
import './styles/canvas.css';
import './styles/sequence.css';
import './styles/views.css';
import './styles/decision.css';
import './styles/cards.css';
import './styles/panel.css';
import './styles/responsive.css';

function onKey(event: KeyboardEvent): void {
  if (event.key === 'Escape' && document.querySelector('#machine-source:popover-open')) return;
  if (event.metaKey || event.ctrlKey || event.altKey) return;
  if (/^(INPUT|SELECT|TEXTAREA)$/.test(document.activeElement?.tagName || '')) return;
  const s = getState();
  const path = currentPath(s);
  const active = currentIndex(s, path);
  const back = () => void goToStep(active - 1);
  const forward = () => void goToStep(active + 1);
  const inScrollArea =
    s.output ||
    Boolean(document.activeElement?.closest('#output, .rail-pane, .steps, .choices, .popover, .card-body'));
  const keys: Record<string, () => void> = {
    ...(!recorded && { r: () => void runCheck() }),
    o: () => {
      if (currentReport(s)?.human) setOutput(!s.output);
    },
    s: () => void pressStep(),
    1: () => focusRegion('machines'),
    2: () => focusRegion('states'),
    3: () => focusRegion('sequence'),
    4: () => focusRegion('timeline'),
    5: () => focusRegion('matrix'),
    6: () => focusRegion('overview'),
    7: () => focusRegion('decision'),
    f: fitCamera,
    '[': togglePanel,
    '/': focusRailFilter,
    i: () => {
      if (s.selection?.kind === 'node' || s.selection?.kind === 'action') setIsolate(!s.isolate);
    },
    '+': () => zoomBy(1.25),
    '=': () => zoomBy(1.25),
    '-': () => zoomBy(0.8),
    ...(!inScrollArea && path.length
      ? {
          Home: () => void goToStep(0),
          End: () => void goToStep(path.length - 1),
        }
      : {}),
    ArrowLeft: back,
    ArrowRight: forward,
    ArrowUp: back,
    ArrowDown: forward,
    Escape: () => {
      if (s.playing || s.loadingExample) void setPlayback(false);
      else if (s.output) setOutput(false);
      else if (s.selection) select(null);
    },
  };
  const action = keys[event.key];
  if (action && !(event.key.startsWith('Arrow') && !path.length)) {
    event.preventDefault();
    action();
  }
}

function Diagnostics() {
  const diagnostics = useApp((s) => s.diagnostics);
  return (
    <div className={`diagnostics${diagnostics.length ? ' visible' : ''}`} role="alert" aria-live="polite">
      {diagnostics.length > 0 && (
        <>
          {diagnostics.some((item) => item.stage) && (
            <strong>{diagnostics.length === 1 ? 'Model diagnostic' : 'Model diagnostics'}</strong>
          )}
          <pre>
            {diagnostics
              .map((item) => {
                const where = item.source
                  ? `${item.source.file}:${item.source.line}:${item.source.column}: `
                  : '';
                return `${where}${item.message}`;
              })
              .join('\n')}
          </pre>
        </>
      )}
    </div>
  );
}

/** The page frame. Its children are elements `App` made once, so folding the panel does not render them from here. */
function Bench({ children }: { children: ReactNode }) {
  const panel = useApp((s) => s.panel);
  return <div className={`bench${panel ? '' : ' panel-folded'}`}>{children}</div>;
}

function Status() {
  const status = useApp((s) => s.status);
  return (
    <p className="sr" id="status" role="status" aria-live="polite">
      {status}
    </p>
  );
}

/** Reports the views to the server after each change to what they show or where the canvas draws them. It runs after
    the canvas has placed its drawings in the same commit, so the report has their new places. */
function ViewReport() {
  useApp(useShallow(viewReportFields));
  useEffect(() => reportViews(getState()));
  return null;
}

/** The page. It reads no state itself, so it renders once; each part below subscribes to what it shows. */
function App() {
  useEffect(() => {
    window.addEventListener('keydown', onKey);
    return () => window.removeEventListener('keydown', onKey);
  }, []);
  return (
    <>
      <Playback />
      <Bench>
        <main className="main">
          <Canvas cards={<Cards />}>
            <Toolbar recorded={recorded} />
            <Diagnostics />
          </Canvas>
        </main>
      </Bench>
      <Popover />
      <Status />
      {!recorded && <ViewReport />}
    </>
  );
}

// Keyboard work gets no motion: see html[data-input="key"] in the styles.
const root = document.documentElement;
window.addEventListener('keydown', () => (root.dataset.input = 'key'), true);
window.addEventListener('pointerdown', () => (root.dataset.input = 'pointer'), true);

// React does not render into the body itself; this element takes no box, so the page lays out as before.
const app = document.createElement('div');
app.id = 'app';
document.body.prepend(app);
createRoot(app).render(<App />);
installHover(app);
if (!recorded) {
  connectEvents(onViewCommand);
  // A click, a key or focus in this page makes it the page an agent works on.
  for (const name of ['pointerdown', 'keydown', 'focus'] as const)
    window.addEventListener(name, reportUse, true);
  // Each new source asks the server once for a result that it kept or was given, so no search runs for it.
  store.subscribe((s, before) => {
    if (s.model && s.gen !== before.gen) void loadKept();
  });
  void loadModel();
}
