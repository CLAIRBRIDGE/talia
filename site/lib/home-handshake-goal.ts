/* The check behind the home page's Figure 2: the TCP model (lib/docs-models/tcp.tal) with one goal. The record is
   lib/recorded/home-handshake.json, made by scripts/record-talia.ts with
     talia check --json --deterministic --exact --max-states 100000 --max-millis 10000 handshake.tal
   The goal and its spec come before the model's text, because one state count covers the whole call: the model's own
   specs come after it and do not run within that count. */

/** The goal as the page shows it. */
export const GOAL = ['reach both_established {', '  all p in peers { connstate[p] == Established }', '}'];
export const GOAL_NAME = 'both_established';
const SPEC = ['spec handshake {', `  check ${GOAL_NAME}`, '  run aptcp', `  expect Witness for ${GOAL_NAME}`, '}'];
export const HANDSHAKE_FILE = 'handshake.tal';
export const HANDSHAKE_CHECK = { maxStates: 100_000, maxMillis: 10_000 };
/** The checked text: the goal, its spec, then the model (lib/docs-models/tcp.tal). */
export const handshakeText = (tcp: string) => `${GOAL.join('\n')}\n\n${SPEC.join('\n')}\n\n${tcp}`;
