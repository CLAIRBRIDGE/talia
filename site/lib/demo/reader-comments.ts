/* The demo sources are Talia's own example files, whose first comments speak to the repository ("compile with
   jugs-execution.tal", "../upstream/LICENSE.md"). The page shows reader-facing comments instead, one for one, so
   every line number the recorded traces and the view use stays right. A line is replaced only while it is still a
   comment, so a sync that moves code onto one of these lines shows the code rather than hiding it. */

type Notes = Record<number, string>;

const JUGS: Notes = {
  1: '# The water jugs puzzle from Die Hard with a Vengeance.',
  2: '# Adapted from tlaplus/Examples/DieHard (MIT License).',
};

const SIMPLE: Notes = {
  1: "# Simple, from Leslie Lamport's Teaching Concurrency.",
  2: '# Adapted from tlaplus/Examples/TeachingConcurrency (MIT License).',
  12: '# Set by the scenario that checks the model.',
};

function forReaders(source: string, notes: Notes) {
  return source
    .split('\n')
    .map((line, i) => (notes[i + 1] !== undefined && line.trimStart().startsWith('#') ? notes[i + 1] : line))
    .join('\n');
}

export const jugsForReaders = (source: string) => forReaders(source, JUGS);
export const simpleForReaders = (source: string) => forReaders(source, SIMPLE);
