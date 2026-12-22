import { count } from '../format';
import {
  currentReport,
  currentRun,
  getState,
  reportCounts,
  runCheck,
  setOutput,
  setScenario,
  togglePanel,
  useApp,
  verdictHeadline,
} from '../store';
import { Logo } from './Logo';
import { Menu } from './Menu';
import { openChecksSheet } from './Rail';

/** The button in the top command bar that folds or opens the floating left sheet. */
function PanelToggle({ open }: { open: boolean }) {
  return (
    <button
      className="panel-toggle"
      type="button"
      aria-label={open ? 'Fold the panel' : 'Open the panel'}
      aria-expanded={open}
      aria-controls="panel"
      aria-keyshortcuts="["
      title={open ? 'Fold the panel ([)' : 'Open the panel ([)'}
      onClick={togglePanel}
    >
      <svg viewBox="0 0 16 16" aria-hidden="true">
        <rect x="1.5" y="2.5" width="13" height="11" rx="2" />
        <path d="M6 2.5v11" />
      </svg>
    </button>
  );
}

/** The primary check button in the top command bar. */
export function RunButton() {
  const busy = useApp((s) => s.busy);
  return (
    <button
      className="btn primary run"
      id="run"
      type="button"
      aria-busy={busy ? 'true' : undefined}
      aria-keyshortcuts="r"
      onClick={() => void runCheck()}
    >
      {busy ? 'Checking…' : 'Run check'}
      <kbd aria-hidden="true">R</kbd>
    </button>
  );
}

function Verdict() {
  const report = useApp(currentReport);
  const hasModel = useApp((s) => Boolean(s.model));
  const panel = useApp((s) => s.panel);
  const preview = useApp((s) => s.reportId === 'preview');
  const acceptViews = useApp((s) => s.acceptViews);
  const output = useApp((s) => s.output);
  // The run on show was made from an earlier save of the model.
  const stale = useApp((s) => {
    const run = currentRun(s);
    return Boolean(run && run.gen !== s.gen);
  });
  if (!report) {
    if (!hasModel) return null;
    return (
      <div className="bar-pill verdict" id="verdict">
        Not checked yet.
      </div>
    );
  }
  const jobs = report.jobs || [];
  const { headline, tone, open } = verdictHeadline(report, preview, acceptViews);
  const displayTone = stale ? '' : tone;
  const displayHeadline = stale ? 'Model changed' : headline;
  const counts = reportCounts(report);
  const conditional = jobs.filter((job) => job.view?.conditional).length;
  return (
    <div
      className={`bar-pill verdict${stale ? ' stale' : ''}`}
      id="verdict"
      data-stale={stale ? '1' : undefined}
    >
      {panel ? (
        <b className={displayTone}>{displayHeadline}</b>
      ) : (
        <button
          type="button"
          className={`verdict-open${displayTone ? ` ${displayTone}` : ''}`}
          title="Open checks ([)"
          onClick={openChecksSheet}
        >
          {displayHeadline}
        </button>
      )}
      {!stale && open != null && <span>{open} not finished</span>}
      {!stale && counts && (
        <span className="counts">
          {count(counts.states)} states, {count(counts.transitions)} transitions
        </span>
      )}
      {report.human && (
        <button
          className="output-toggle"
          type="button"
          aria-pressed={output}
          aria-keyshortcuts="o"
          onClick={() => setOutput(!getState().output)}
        >
          Output
          <kbd aria-hidden="true">O</kbd>
        </button>
      )}
      {!stale && conditional > 0 && <span>{conditional} conditional on an unverified view</span>}
      {!stale &&
        (report.report_file ? (
          <span>from {report.report_file.split(/[\\/]/).pop()}</span>
        ) : (
          report.cached && <span>kept result</span>
        ))}
      {preview && <span>Run check for the full result</span>}
      {stale && <span>previous run: {headline} — press Run check</span>}
    </div>
  );
}

/** Options for the top-bar Scenario menu, marking scenarios that no spec runs. */
export function scenarioOptions(
  scenarioNames: string[],
  unrunNames: string[],
): { value: string; text: string }[] {
  const unrun = new Set(unrunNames);
  return [
    ...(scenarioNames.length > 1 ? [{ value: '', text: 'All scenarios' }] : []),
    ...scenarioNames.map((name) => ({
      value: name,
      text: unrun.has(name) ? `${name} (no spec runs it)` : name,
    })),
  ];
}

/** Floating top-left command bar split into two islands: model controls + run verdict. */
export function Toolbar() {
  const panel = useApp((s) => s.panel);
  const sources = useApp((s) => s.sources);
  const scenarioNames = useApp((s) => s.scenarios);
  const unrunNames = useApp((s) => s.unrunScenarios);
  const scenario = useApp((s) => s.scenario);
  const hasModel = useApp((s) => Boolean(s.model));
  const scenarios = scenarioOptions(scenarioNames, unrunNames);
  return (
    <header className="toolbar" aria-label="Model controls and verdict">
      <div className="bar-pill rail-bar">
        <PanelToggle open={panel} />
        <div className="mark">
          <Logo />
        </div>
        {sources && (
          <span className="sources" title={sources}>
            {sources}
          </span>
        )}
        {scenarioNames.length > 0 && (
          <Menu label="Scenario" options={scenarios} value={scenario} onChange={setScenario} />
        )}
        {hasModel && <RunButton />}
      </div>
      <Verdict />
    </header>
  );
}
