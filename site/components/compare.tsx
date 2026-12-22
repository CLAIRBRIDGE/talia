'use client';

import { tokens } from '@/components/demo/parts';

/* TLA+ vs Talia comparison section. Unused on purpose: parked until patterns in binders are implemented and the
   Paxos port is updated; the Talia half below is the planned syntax, never compiled. */

// tlaplus/Examples specifications/Paxos/Paxos.tla, lines 152-158 (Lamport), verbatim.
const TLA = `Phase2b(a) == \\E m \\in msgs : /\\ m.type = "2a"
                              /\\ m.bal \\geq maxBal[a]
                              /\\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
                              /\\ maxVBal' = [maxVBal EXCEPT ![a] = m.bal]
                              /\\ maxVal' = [maxVal EXCEPT ![a] = m.val]
                              /\\ Send([type |-> "2b", acc |-> a,
                                       bal |-> m.bal, val |-> m.val])`;

// The planned form of the port's phase2b, with patterns in binders (not implemented yet, so not compiled).
// Writes are the port's, verbatim; the pattern binder replaces the three helpers.
const TALIA = `action phase2b(acceptor: Acceptor) {
  choose Accept(ballot, value) in messages {
    require ballot >= max_ballot[acceptor]
    next {
      max_ballot'[acceptor]       = ballot
      max_voted_ballot'[acceptor] = ballot
      max_value'[acceptor]        = value
      messages'                   = messages union {
        Accepted(acceptor: acceptor, ballot: ballot, value: value),
      }
    }
  }
}`;

function Snippet({ label, source, code }: { label: string; source: string; code: string }) {
  return (
    <figure className="min-w-0">
      <figcaption className="flex items-baseline justify-between gap-3 border-b border-(--rule) px-3 py-2 text-[13px]">
        <span className="font-medium text-(--ink)">{label}</span>
        <span className="truncate text-(--muted)">{source}</span>
      </figcaption>
      <pre className="t-mono t-scroll overflow-x-auto px-3 py-3 text-[12px] leading-[1.6]">{code}</pre>
    </figure>
  );
}

export function Compare({ className = '' }: { className?: string }) {
  return (
    <div className={`rounded-xl border border-(--rule-strong) bg-(--surface) ${className}`}>
      <p className="border-b border-(--rule) px-3 py-2.5 text-[14px] text-(--ink-2)">
        <span className="font-serif text-[16px] text-(--ink)">Paxos, phase 2b.</span> An acceptor votes for a proposal.
      </p>
      <div className="grid lg:grid-cols-2">
        <Snippet label="TLA+" source="Paxos.tla, Lamport" code={TLA} />
        <div className="border-t border-(--rule) lg:border-t-0 lg:border-l">
          <figure className="min-w-0">
            <figcaption className="flex items-baseline justify-between gap-3 border-b border-(--rule) px-3 py-2 text-[13px]">
              <span className="font-medium text-(--ink)">Talia</span>
              <span className="truncate text-(--muted)">029 K syntax, not compiled yet</span>
            </figcaption>
            <pre className="t-mono t-scroll overflow-x-auto px-3 py-3 text-[12px] leading-[1.6]">
              {TALIA.split('\n').map((l, i) => (
                // biome-ignore lint/suspicious/noArrayIndexKey: static lines
                <div key={i}>{l ? tokens(l) : ' '}</div>
              ))}
            </pre>
          </figure>
        </div>
      </div>
    </div>
  );
}
