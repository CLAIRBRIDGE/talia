// Add a compact decision table to a check report while preserving its original graph and source record.
import { projectGraph } from './src/decision';
const [reportName, graphName] = Bun.argv.slice(2);
const report = await Bun.file(reportName).json();
const { run, graph } = await Bun.file(graphName).json();
if (!run || report.graph_run !== run) throw new Error('The report and graph must come from the same run.');
if (
  report.stopped ||
  report.jobs.some((job: import('./src/types').Job) => job.incomplete) ||
  new Set(report.jobs.map((job: import('./src/types').Job) => job.scenario)).size !== 1
)
  throw new Error('Expected one complete scenario.');
const table = projectGraph(graph);
if (!table) throw new Error('Expected a complete graph with a single action sequence.');
process.stdout.write(JSON.stringify({ ...report, decision_flow: table }));
