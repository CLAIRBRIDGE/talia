"""Decode and compare the two-integer Jugs state mapping used by TLC tests."""

from collections import deque
from pathlib import Path
import re

from scripts.conformance.check_compiled import MESSAGE
from scripts.tlc.tlc_graph import Graph, compare, read_graph as decode_graph

State = tuple[int, int]


def state_values(text: str, generated: bool) -> State:
    names = ('v_big', 'v_small') if generated else ('big', 'small')
    values = {}
    for line in text.splitlines():
        if not line.startswith('/\\ '):
            continue
        match = re.fullmatch(r'/\\ (\w+) = (-?\d+)', line)
        if not match or match[1] in values:
            raise ValueError(f'unsupported or duplicate integer state field: {line}')
        values[match[1]] = int(match[2])
    if set(values) != set(names):
        raise ValueError(f'expected exactly {names}; got {values}')
    return values[names[0]], values[names[1]]


def read_graph(path: Path, generated: bool) -> Graph:
    return decode_graph(path, lambda text: state_values(text, generated))


def trace(output: str, generated: bool) -> list[State]:
    states = [state_values(body, generated) for code, severity, body in MESSAGE.findall(output)
              if code in ('2216', '2217') and severity == '4']
    if not states:
        raise ValueError('TLC did not supply a state trace')
    return states


def check_trace(states: list[State], graph: Graph, goal) -> dict:
    if not states or states[0] not in graph.initial:
        raise ValueError('trace does not start in an initial state')
    if any(edge not in graph.edges for edge in zip(states, states[1:])):
        raise ValueError('trace uses an edge outside the complete reference graph')
    if not goal(states[-1]):
        raise ValueError('trace does not end at the intended target')
    queue = deque((state, 0) for state in graph.initial)
    visited = set(graph.initial)
    while queue:
        state, distance = queue.popleft()
        if goal(state):
            if len(states) - 1 != distance:
                raise ValueError('BFS trace is not shortest in the reference graph')
            return {'states': states, 'steps': distance, 'valid': True, 'shortest': True}
        for before, after in graph.edges:
            if before == state and after not in visited:
                visited.add(after)
                queue.append((after, distance + 1))
    raise ValueError('target is unreachable in the reference graph')
