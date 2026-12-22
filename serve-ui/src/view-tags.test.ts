import { beforeEach, describe, expect, test } from 'bun:test';
import recorded from '../fixtures/view-tags.recorded.json';
import { disclosureNoteFontSize, machinesContent, machinesDisclosure } from './components/Machines';
import {
  autoVisibleMachines,
  computedOnlyFallbackMachines,
  isFallbackMachine,
  isUnwrittenFallbackMachine,
  MAX_AUTO_FALLBACK_MACHINES,
  machineKind,
  machineNodeFromValue,
  machineNodeOf,
  overflowFallbackMachines,
  unwrittenFallbackMachines,
} from './diagram';
import { wrapActionName } from './layout';
import {
  addView,
  alongArrow,
  getState,
  hideMachine,
  initialState,
  machineViewId,
  removeView,
  store,
} from './store';
import type { DiagramEdge, Machine, MachineKind, Model, Transition } from './types';
import { machineReason } from './views';

const cases = recorded as unknown as Record<string, Model>;

function syntheticMachine(
  state: string,
  kind: MachineKind,
  { trivial = false, unwritten = false }: { trivial?: boolean; unwritten?: boolean } = {},
): Machine {
  const from = kind === 'bool' ? 'False' : 'None';
  const to = kind === 'bool' ? 'True' : 'Some';
  const edges: DiagramEdge[] = unwritten
    ? [{ action: 'noop', from: 'any', to: { kind: 'any' }, preserves: true }]
    : [
        {
          action: `set_${state}`,
          from,
          to: { kind: 'state', name: to },
          preserves: false,
        },
      ];
  return {
    state,
    kind,
    enum: kind === 'bool' ? 'Bool' : kind === 'tags' ? 'Option(Int)' : 'Phase',
    trivial,
    nodes:
      kind === 'bool'
        ? [
            { name: 'False', kind: 'variant', initial: true },
            { name: 'True', kind: 'variant', initial: false },
          ]
        : [
            { name: 'None', kind: 'variant', initial: true },
            { name: 'Some', kind: 'variant', initial: false },
          ],
    edges,
  };
}

describe('tag and Bool fallback machines', () => {
  test('recorded view-tags fixtures cover all 6 final view models with expected kinds, nodes, writes, and qualified names', () => {
    expect(cases.lease_lock.machines.map((m) => [m.state, m.kind, m.trivial])).toEqual([
      ['holder', 'tags', false],
    ]);
    expect(cases.bool_flag.machines.map((m) => [m.state, m.kind, m.trivial])).toEqual([
      ['busy', 'bool', false],
      ['ready', 'bool', true],
    ]);
    expect(cases.slots.machines.map((m) => [m.state, m.kind, m.map, m.trivial])).toEqual([
      ['slot', 'tags', true, false],
    ]);
    expect(cases.h03_mapkey.machines.map((m) => [m.state, m.kind, m.map, m.trivial])).toEqual([
      ['held', 'tags', true, false],
    ]);
    expect(cases.type_ok.machines.map((m) => [m.state, m.kind, m.trivial])).toEqual([['flag', 'bool', true]]);
    const typeOkEdge = cases.type_ok.machines[0]?.edges[0];
    expect(typeOkEdge?.action).toBe('step');
    expect(typeOkEdge?.to.source).toBe('!flag');
    expect(typeOkEdge?.delta_full?.map((d) => d.target)).toEqual(["flag'"]);

    expect(cases.top.machines.map((m) => [m.state, m.kind, m.trivial])).toEqual([
      ['top.phase', 'enum', false],
      ['left.phase', 'enum', false],
    ]);
    const topWrite = cases.top.machines[0]?.edges.find((e) => e.action === 'start');
    const leftWrite = cases.top.machines[1]?.edges.find((e) => e.action === 'poke');
    expect(topWrite?.delta_full?.map((d) => d.target)).toEqual(["top.phase'"]);
    expect(leftWrite?.delta_full?.map((d) => d.target)).toEqual(["left.phase'"]);
  });

  test('machineNodeOf normalizes known values including module-qualified constructors and returns null for unknown values', () => {
    const enumNodes = new Set(['Placed', 'Paid']);
    expect(machineNodeOf('Placed', 'enum', enumNodes)).toBe('Placed');
    expect(machineNodeOf('Unknown', 'enum', enumNodes)).toBeNull();

    const optNodes = new Set(['None', 'Some']);
    expect(machineNodeOf('None', 'tags', optNodes)).toBe('None');
    expect(machineNodeOf('Some(value: 1)', 'tags', optNodes)).toBe('Some');
    expect(machineNodeOf('Some(value: Some(value: 1))', 'tags', optNodes)).toBe('Some');
    expect(machineNodeOf('Other(x: 1)', 'tags', optNodes)).toBeNull();
    expect(machineNodeOf('(1, 2)', 'tags', optNodes)).toBeNull();
    expect(machineNodeOf('{1: Free}', 'tags', optNodes)).toBeNull();
    expect(machineNodeOf('42', 'tags', optNodes)).toBeNull();

    const slotNodes = new Set(['Free', 'Held']);
    expect(machineNodeOf('Held(by: 2)', 'tags', slotNodes)).toBe('Held');
    expect(machineNodeOf('Free', 'tags', slotNodes)).toBe('Free');

    const qualNodes = new Set(['mod.Free', 'mod.Held']);
    expect(machineNodeOf('mod.Held(by: 2)', 'tags', qualNodes)).toBe('mod.Held');
    expect(machineNodeOf('mod.Free', 'tags', qualNodes)).toBe('mod.Free');
    expect(machineNodeOf('other.Held(by: 2)', 'tags', qualNodes)).toBeNull();

    const boolNodes = new Set(['False', 'True']);
    expect(machineNodeOf('true', 'bool', boolNodes)).toBe('True');
    expect(machineNodeOf('false', 'bool', boolNodes)).toBe('False');
    expect(machineNodeOf('True', 'bool', boolNodes)).toBe('True');
    expect(machineNodeOf('maybe', 'bool', boolNodes)).toBeNull();
  });

  test('machineNodeFromValue reads structured records, booleans, and strings directly and rejects unknowns', () => {
    const qualNodes = new Set(['mod.Free', 'mod.Held']);
    expect(machineNodeFromValue({ record: 'mod.Held', fields: { by: 2 } }, 'tags', qualNodes)).toBe(
      'mod.Held',
    );
    expect(machineNodeFromValue({ record: 'mod.Free', fields: {} }, 'tags', qualNodes)).toBe('mod.Free');
    expect(machineNodeFromValue('mod.Free', 'tags', qualNodes)).toBe('mod.Free');
    expect(machineNodeFromValue({ record: 'mod.Unknown', fields: {} }, 'tags', qualNodes)).toBeNull();

    const optNodes = new Set(['None', 'Some']);
    expect(
      machineNodeFromValue(
        {
          record: 'Some',
          fields: { value: { record: 'Some', fields: { value: 1 } } },
        },
        'tags',
        optNodes,
      ),
    ).toBe('Some');
    expect(machineNodeFromValue({ record: 'None', fields: {} }, 'tags', optNodes)).toBe('None');
    expect(machineNodeFromValue({ record: 'Other', fields: { x: 1 } }, 'tags', optNodes)).toBeNull();
    expect(machineNodeFromValue({ tuple: [1, 2] }, 'tags', optNodes)).toBeNull();
    expect(machineNodeFromValue(42, 'tags', optNodes)).toBeNull();
    expect(machineNodeFromValue(null, 'tags', optNodes)).toBeNull();

    const boolNodes = new Set(['False', 'True']);
    expect(machineNodeFromValue(true, 'bool', boolNodes)).toBe('True');
    expect(machineNodeFromValue(false, 'bool', boolNodes)).toBe('False');
    expect(machineNodeFromValue('maybe', 'bool', boolNodes)).toBeNull();
    expect(machineNodeFromValue({ record: 'Other', fields: {} }, 'bool', boolNodes)).toBeNull();

    const enumNodes = new Set(['Placed', 'Paid']);
    expect(machineNodeFromValue('Placed', 'enum', enumNodes)).toBe('Placed');
    expect(machineNodeFromValue('Unknown', 'enum', enumNodes)).toBeNull();
  });

  test('autoVisibleMachines caps fallback models at 4 (tags first, then bool), excludes unwritten fallbacks, and keeps all enum machines', () => {
    // 6 enum machines (including an unwritten one) -> all 6 open, 0 overflow
    const enums = [
      ...Array.from({ length: 5 }, (_, i) => syntheticMachine(`e${i}`, 'enum')),
      syntheticMachine('e5', 'enum', { unwritten: true }),
    ];
    expect(isUnwrittenFallbackMachine(enums[5] as Machine)).toBe(false);
    expect(autoVisibleMachines(enums).map((m) => m.state)).toEqual(['e0', 'e1', 'e2', 'e3', 'e4', 'e5']);
    expect(overflowFallbackMachines(enums)).toEqual([]);
    expect(unwrittenFallbackMachines(enums)).toEqual([]);

    // Unwritten fallback machines do not open or consume any of the 4 auto-open slots, and stay out of overflow
    const fallbacks = [
      syntheticMachine('u1', 'tags', { unwritten: true }),
      syntheticMachine('t1', 'tags'),
      syntheticMachine('t2', 'tags'),
      syntheticMachine('u2', 'bool', { unwritten: true }),
      syntheticMachine('b1', 'bool'),
      syntheticMachine('b2', 'bool'),
      syntheticMachine('b3', 'bool'),
      syntheticMachine('b4', 'bool'),
      syntheticMachine('b_triv', 'bool', { trivial: true }),
      syntheticMachine('u_triv', 'bool', { trivial: true, unwritten: true }),
    ];
    expect(MAX_AUTO_FALLBACK_MACHINES).toBe(4);
    expect(isUnwrittenFallbackMachine(fallbacks[0] as Machine)).toBe(true);
    expect(isUnwrittenFallbackMachine(fallbacks[1] as Machine)).toBe(false);
    expect(autoVisibleMachines(fallbacks).map((m) => m.state)).toEqual(['t1', 't2', 'b1', 'b2']);
    expect(overflowFallbackMachines(fallbacks).map((m) => m.state)).toEqual(['b3', 'b4']);
    expect(unwrittenFallbackMachines(fallbacks).map((m) => m.state)).toEqual(['u1', 'u2', 'u_triv']);
    expect(computedOnlyFallbackMachines(fallbacks).map((m) => m.state)).toEqual(['b_triv']);
    expect(computedOnlyFallbackMachines(cases.bool_flag.machines).map((m) => m.state)).toEqual(['ready']);
    expect(unwrittenFallbackMachines(cases.bool_flag.machines)).toEqual([]);
    expect(isFallbackMachine(fallbacks[0] as Machine)).toBe(true);
    expect(machineKind({})).toBe('enum');
  });

  test('machinesDisclosure names static code extraction, hidden overflow count, computed-only states, and unwritten fallback machines', () => {
    const enumNote = machinesDisclosure([syntheticMachine('phase', 'enum')], 0);
    expect(enumNote).toContain("Drawn from the actions' code, not from a run");
    expect(enumNote).toContain('may never run');

    const boolNote = machinesDisclosure(
      cases.bool_flag.machines,
      0,
      unwrittenFallbackMachines(cases.bool_flag.machines),
      computedOnlyFallbackMachines(cases.bool_flag.machines),
    );
    expect(boolNote).toContain("Drawn from the actions' code, not from a run");
    expect(boolNote).toContain('may never run');
    expect(boolNote).toContain('Written only with computed values: ready.');
    expect(boolNote).not.toContain('Not written by any action');

    const tagsNote = machinesDisclosure(cases.lease_lock.machines, 0);
    expect(tagsNote).toContain('by constructor tag');
    expect(tagsNote).toContain('may never run');

    const overflowNote = machinesDisclosure(cases.bool_flag.machines, 3);
    expect(overflowNote).toContain('3 more in Add view.');

    const unwrittenNote = machinesDisclosure(cases.bool_flag.machines, 0, [
      syntheticMachine('cfg', 'bool', { unwritten: true }),
      syntheticMachine('mode', 'tags', { unwritten: true }),
    ]);
    expect(unwrittenNote).toContain('Not written by any action: cfg, mode.');
  });

  test('empty-machines message distinguishes computed-only Bool variables from models with no enum, sum, or Bool state', () => {
    const computedOnlyContent = machinesContent(
      {
        ...initialState,
        model: cases.type_ok,
      },
      { w: 800, h: 600 },
    );
    expect(computedOnlyContent.box).toBeNull();
    expect(computedOnlyContent.emptyNotice).toBe('Written only with computed values: flag.');
    expect(computedOnlyContent.message).toBe(
      'Written only with computed values: flag. Press Run check to draw reachable states.',
    );

    const intOnlyContent = machinesContent(
      {
        ...initialState,
        model: { machines: [], actions: [], properties: [], state: [] },
      },
      { w: 800, h: 600 },
    );
    expect(intOnlyContent.box).toBeNull();
    expect(intOnlyContent.emptyNotice).toBeUndefined();
    expect(intOnlyContent.message).toBe(
      'No state variable here has an enum, sum or Bool type to draw as a machine. Press Run check to draw reachable states.',
    );
  });

  test('disclosureNoteFontSize keeps the note readable (>= 10 CSS px) on shrunk desktop models, capped at 20 SVG px, and at 11 px on phones', () => {
    expect(disclosureNoteFontSize({ w: 320, h: 160 }, { w: 900, h: 700 }, false)).toBe(11);
    expect(disclosureNoteFontSize({ w: 320, h: 160 }, { w: 340, h: 480 }, true)).toBe(11);
    expect(disclosureNoteFontSize({ w: 1800, h: 900 }, { w: 340, h: 480 }, true)).toBe(11);

    // Wide desktop diagram fitted at ~0.54 (like tcp): scaled fontSize * k stays >= 10 CSS px and <= 20 SVG px
    const fsDesktop = disclosureNoteFontSize({ w: 1600, h: 800 }, { w: 900, h: 700 }, false);
    const kDesktop = Math.min(1, (0.96 * 900) / 1600, (0.96 * 700) / 848);
    expect(fsDesktop).toBeLessThanOrEqual(20);
    expect(fsDesktop * kDesktop).toBeGreaterThanOrEqual(10);

    // Extreme shrink caps SVG fontSize at 20 (never grows to 56 px)
    expect(disclosureNoteFontSize({ w: 5000, h: 2500 }, { w: 800, h: 600 }, false, 0.21)).toBe(20);
  });

  test('wrapActionName breaks qualified action names at dots instead of mid-identifier underscores', () => {
    expect(wrapActionName('lease_lock.acquire')).toEqual(['lease_lock.', 'acquire']);
    expect(wrapActionName('lease_lock.release')).toEqual(['lease_lock.', 'release']);
    expect(wrapActionName('top.start')).toEqual(['top.start']);
    expect(wrapActionName('renew')).toEqual(['renew']);
    expect(wrapActionName('very_long_action_name')).toEqual(['very_long_', 'action_name']);
  });
});

describe('alongArrow on tags and Bool transitions', () => {
  beforeEach(() => {
    store.setState(initialState, true);
  });

  test('matches tags transitions using structured record tags including nested and map-valued changes', () => {
    store.setState(
      {
        ...initialState,
        model: {
          machines: [...cases.lease_lock.machines, ...cases.slots.machines],
          actions: [],
          properties: [],
          state: [],
        },
      },
      true,
    );

    const toSome: Transition = {
      action: 'lease_lock.acquire',
      arguments: [{ name: 'c', value: 1 }],
      changes: [
        {
          path: 'holder',
          before: { record: 'None', fields: {} },
          after: { record: 'Some', fields: { value: 1 } },
        },
      ],
      successor: 's1',
    };
    const toNone: Transition = {
      action: 'lease_lock.clear',
      arguments: [],
      changes: [
        {
          path: 'holder',
          before: { record: 'Some', fields: { value: 1 } },
          after: { record: 'None', fields: {} },
        },
      ],
      successor: 's0',
    };

    expect(alongArrow([toSome, toNone], 'holder|any>Some')).toEqual([toSome]);
    expect(alongArrow([toSome, toNone], 'holder|None>Some')).toEqual([toSome]);
    expect(alongArrow([toSome, toNone], 'holder|Some>None')).toEqual([toNone]);

    const takeSlot: Transition = {
      action: 'take',
      arguments: [
        { name: 'r', value: 1 },
        { name: 'c', value: 2 },
      ],
      changes: [
        {
          path: 'slot',
          before: { map: [{ key: 1, value: 'Free' }] },
          after: {
            map: [{ key: 1, value: { record: 'Held', fields: { by: 2 } } }],
          },
        },
      ],
      successor: 's2',
    };
    expect(alongArrow([takeSlot], 'slot|Free>Held')).toEqual([takeSlot]);
    expect(alongArrow([takeSlot], 'slot|Held>Free')).toEqual([]);
  });

  test('matches Bool transitions using structured booleans (false -> True / true -> False)', () => {
    store.setState(
      {
        ...initialState,
        model: cases.bool_flag,
      },
      true,
    );

    const start: Transition = {
      action: 'start',
      arguments: [],
      changes: [{ path: 'busy', before: false, after: true }],
      successor: 's1',
    };
    const stop: Transition = {
      action: 'stop',
      arguments: [],
      changes: [{ path: 'busy', before: true, after: false }],
      successor: 's0',
    };

    expect(alongArrow([start, stop], 'busy|False>True')).toEqual([start]);
    expect(alongArrow([start, stop], 'busy|True>False')).toEqual([stop]);
    expect(alongArrow([start, stop], 'busy|any>any')).toEqual([start, stop]);
  });
});

describe('overflow and closeable auto-opened fallback machines in Add view', () => {
  beforeEach(() => {
    store.setState(initialState, true);
  });

  test('overflow machines beyond 4 can be added and removed individually', () => {
    const machines = [
      syntheticMachine('t1', 'tags'),
      syntheticMachine('t2', 'tags'),
      syntheticMachine('b1', 'bool'),
      syntheticMachine('b2', 'bool'),
      syntheticMachine('b3', 'bool'),
      syntheticMachine('b4', 'bool'),
    ];
    store.setState(
      {
        ...initialState,
        model: { machines, actions: [], properties: [], state: [] },
      },
      true,
    );

    expect(machineReason(getState())).toBeUndefined();
    expect(machineReason(getState(), 'b3')).toBeUndefined();
    expect(machineReason(getState(), 'b1')).toContain('not in Add view');

    addView('machine', 'b3');
    expect(machineViewId(getState(), 'b3')).toBe(1);
    expect(machineReason(getState(), 'b3')).toBe('Already on the canvas.');
    expect(machineReason(getState(), 'b4')).toBeUndefined();

    addView('machine');
    expect(machineViewId(getState(), 'b4')).toBe(2);
    expect(machineReason(getState())).toBe('Every machine is on the canvas.');

    removeView(1);
    expect(machineViewId(getState(), 'b3')).toBe(0);
    expect(machineViewId(getState(), 'b4')).toBe(1);
  });

  test('auto-opened fallback machines can be hidden, appear in Add view, and re-open cleanly', () => {
    store.setState(
      {
        ...initialState,
        model: cases.lease_lock,
      },
      true,
    );

    expect(machineReason(getState())).toBe('All machines are already on the canvas.');

    hideMachine('holder');
    expect(getState().hiddenMachines).toEqual(['holder']);
    expect(machineReason(getState())).toBeUndefined();
    expect(machineReason(getState(), 'holder')).toBeUndefined();

    addView('machine', 'holder');
    expect(getState().hiddenMachines).toEqual([]);
    expect(getState().views).toEqual([]);
    expect(machineReason(getState())).toBe('All machines are already on the canvas.');
  });
});
