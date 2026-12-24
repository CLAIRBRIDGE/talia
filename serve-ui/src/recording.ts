import type { StepSource } from './store/stepping';
import type { BlockedAction, ModelPayload, Report, StateGraphAnswer, Transition, Value } from './types';

export type Recording = {
  payload: ModelPayload;
  layouts: Record<string, string>;
  report: Report;
  graph: StateGraphAnswer;
};

export type Walks = Record<
  string,
  {
    initial: { name: string; domain: Value[]; codes?: number[] }[];
    count: number;
    replies: {
      transitions: Omit<Transition, 'successor'>[];
      blocked: BlockedAction[];
      step_takes: Record<string, boolean>;
    }[];
    successors: number[][];
  }
>;

// Keep the stepping data off the critical path. Each scenario has its own
// numbering, so an earlier walk cannot accidentally pick up another's replies.
export function recordedSteps(load: () => Promise<Walks>): StepSource {
  let data: Promise<Walks> | undefined;
  function walks() {
    data ??= load().catch((err) => {
      data = undefined;
      throw err;
    });
    return data;
  }
  return {
    async start(scenario) {
      const walk = (await walks())[scenario];
      const states = Array.from({ length: walk.count }, (_, i) => ({
        id: `${scenario}:${i}`,
        values: walk.initial.map(({ name, domain, codes }) => ({ name, value: domain[codes?.[i] ?? 0] })),
      }));
      return { scenario, states };
    },
    async successors(id) {
      const [scenario, index] = id.split(':');
      const walk = (await walks())[scenario];
      const [replyId, ...targets] = walk.successors[Number(index)];
      const reply = walk.replies[replyId];
      return {
        ...reply,
        transitions: reply.transitions.map((t, i) => ({ ...t, successor: `${scenario}:${targets[i]}` })),
      };
    },
  };
}
