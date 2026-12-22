"""Strict DOT graph envelope decoding; each suite supplies its own value mapping."""

from dataclasses import dataclass
import json
from pathlib import Path
import re


@dataclass
class Graph:
    states: set[tuple]
    edges: set[tuple[tuple, tuple]]
    initial: set[tuple]


def generated_fields(build, names):
    declarations = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))['declarations']
    fields = []
    for name in names:
        matches = [item['generated'] for item in declarations
                   if item['name'] == name and item['generated'].startswith('v_')]
        if len(matches) != 1:
            raise ValueError(f'expected one emitted state field for {name}, got {matches}')
        fields.append(matches[0])
    if len(set(fields)) != len(fields):
        raise ValueError('multiple source names map to the same emitted state field')
    return tuple(fields)


def read_graph(path, decode):
    text = Path(path).read_text(encoding='utf-8')
    nodes, initial = {}, set()
    for match in re.finditer(r'^(-?\d+) \[label="((?:\\.|[^"\\])*)"([^\n]*)', text, re.M):
        state = decode(json.loads('"' + match[2] + '"'))
        if match[1] in nodes:
            raise ValueError('duplicate fingerprint in DOT graph')
        if state in nodes.values():
            raise ValueError('multiple fingerprints decode to the same state')
        nodes[match[1]] = state
        if 'style = filled' in match[3]:
            initial.add(state)
    edges = set()
    for left, right in re.findall(r'^(-?\d+) -> (-?\d+)', text, re.M):
        if left not in nodes or right not in nodes:
            raise ValueError('edge has an unknown endpoint')
        edges.add((nodes[left], nodes[right]))
    if not nodes or not initial:
        raise ValueError('missing states or initial states')
    return Graph(set(nodes.values()), edges, initial)


def compare(reference, generated):
    for field in ('states', 'edges', 'initial'):
        expected, actual = getattr(reference, field), getattr(generated, field)
        if expected != actual:
            raise ValueError(f'{field} differ: missing={sorted(expected - actual)}, extra={sorted(actual - expected)}')
    return {'states': len(reference.states), 'transitions': len(reference.edges),
            'initial_states': len(reference.initial), 'equivalent': True}
