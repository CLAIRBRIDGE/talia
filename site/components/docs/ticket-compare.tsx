import { TicketCompareClient } from './ticket-compare-client';
import type { State, TicketData } from './ticket-grid';
import { ticketData } from './ticket-states';

// Follow one path through the passing graph. The failing run comes from the checker's counterexample.
function joinedPath({ edges }: TicketData) {
  const sale = edges.find(([, to]) => to[0] === 'Bought' && to[1] === 'Browsing');
  const refusal = edges.find(([from, to]) => from[0] === 'Bought' && from[1] === 'Browsing' && to[1] === 'Refused');
  if (!sale || !refusal) throw new Error('Expected a sale followed by a refusal in tickets_joined');
  return [sale[0], sale[1], refusal[1]];
}

function Run({ data, path, split }: { data: TicketData; path: State[]; split: boolean }) {
  const pass = data.verdict.good;
  return (
    <>
      <div className="p-4">
        <table className="w-full table-fixed border-separate border-spacing-1 text-center text-sm">
          <caption className="pb-3 text-left text-(--ink-2)">
            {split ? 'Both buyers can check before either buys.' : 'Checking and buying happen in one step.'}
          </caption>
          <thead>
            <tr>
              <th className="w-9 font-mono text-xs font-normal text-(--ink-2)">Step</th>
              <th>Buyer 1</th>
              <th>Buyer 2</th>
            </tr>
          </thead>
          <tbody>
            {path.slice(1).map((state, index) => (
              <tr key={state.join('-')}>
                <th scope="row" className="font-mono text-xs font-normal text-(--ink-2)">
                  0{index + 1}
                </th>
                {state.map((stage, i) => {
                  if (stage === path[index][i])
                    return (
                      <td key={i === 0 ? 'a' : 'b'}>
                        <div className="border-t border-dashed border-(--rule)" />
                      </td>
                    );
                  const label =
                    stage === 'Checked'
                      ? 'Sees 1 left'
                      : stage === 'Refused'
                        ? 'Sold out'
                        : split
                          ? 'Buys ticket'
                          : 'Checks & buys';
                  return (
                    <td
                      key={i === 0 ? 'a' : 'b'}
                      className={`rounded-md px-1 py-2 font-medium ${stage === 'Bought' ? 'bg-(--mark) text-(--mark-ink)' : 'bg-(--sunk) text-(--ink-2)'}`}
                    >
                      {label}
                    </td>
                  );
                })}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <div
        className={`flex items-center gap-3 px-4 py-3 ${pass ? 'bg-(--holds-soft) text-(--holds)' : 'bg-(--violation-soft) text-(--violation)'}`}
      >
        <strong className="shrink-0 font-mono">{pass ? '✓ PASS' : '✕ FAIL'}</strong>
        {pass ? 'Only one buyer gets the ticket.' : 'The same ticket sold twice.'}
      </div>
    </>
  );
}

export function TicketCompare() {
  const joined = ticketData('tickets_joined');
  const race = ticketData('tickets');
  return (
    <TicketCompareClient
      joined={<Run data={joined} path={joinedPath(joined)} split={false} />}
      split={<Run data={race} path={race.trace.map((step) => step.state)} split />}
    />
  );
}
