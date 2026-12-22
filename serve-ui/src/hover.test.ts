import { describe, expect, test } from 'bun:test';
import {
  actionLink,
  hotSelector,
  joinLinks,
  nodeLink,
  parseLink,
  stepLink,
  tokensOf,
  varLink,
} from './hover';

describe('tokens', () => {
  test('plain names read as they are', () => {
    expect(stepLink(3)).toBe('step:3');
    expect(actionLink('buy')).toBe('action:buy');
    expect(varLink('tickets')).toBe('var:tickets');
    expect(nodeLink('stage', 'Bought')).toBe('node:stage:Bought');
  });

  test('a space, a colon, a quote or a backslash in a name stays inside one token', () => {
    const token = nodeLink('a b:c', 'x"y\\z]');
    expect(token).not.toMatch(/[\s"\\[\]]/);
    expect(token.split(':')).toHaveLength(3);
    expect(tokensOf(joinLinks(token, stepLink(1)))).toEqual([token, 'step:1']);
  });

  test('every token reads back to what made it', () => {
    expect(parseLink(stepLink(12))).toEqual({ kind: 'step', step: 12 });
    expect(parseLink(actionLink('send msg'))).toEqual({ kind: 'action', name: 'send msg' });
    expect(parseLink(varLink('stage'))).toEqual({ kind: 'var', name: 'stage' });
    expect(parseLink(nodeLink('m:1', 'S 2'))).toEqual({ kind: 'node', machine: 'm:1', state: 'S 2' });
    expect(parseLink(actionLink('ünï'))).toEqual({ kind: 'action', name: 'ünï' });
  });

  test('a token the page does not write reads as nothing', () => {
    expect(parseLink('step:x')).toBeNull();
    expect(parseLink('node:only')).toBeNull();
    expect(parseLink('action:%E0%A4')).toBeNull();
    expect(parseLink('var:a"b')).toBeNull();
    expect(parseLink('stage')).toBeNull();
  });

  test('links drops empty parts and repeats, and gives nothing for no tokens', () => {
    expect(joinLinks(stepLink(1), null, undefined, false, stepLink(1), actionLink('buy'))).toBe(
      'step:1 action:buy',
    );
    expect(joinLinks()).toBeUndefined();
    expect(joinLinks(null, false)).toBeUndefined();
  });

  test('tokensOf splits on any run of spaces', () => {
    expect(tokensOf('  step:1   var:x ')).toEqual(['step:1', 'var:x']);
    expect(tokensOf(null)).toEqual([]);
    expect(tokensOf(undefined)).toEqual([]);
  });
});

describe('hotSelector', () => {
  test('one whole-token attribute match for each token', () => {
    expect(hotSelector([stepLink(3), actionLink('buy')])).toBe(
      '[data-links~="step:3"],[data-links~="action:buy"]',
    );
  });

  test('an encoded name keeps the selector valid', () => {
    expect(hotSelector([nodeLink('a b', 'c"d')])).toBe('[data-links~="node:a%20b:c%22d"]');
  });

  test('a repeated token is matched once', () => {
    expect(hotSelector(['var:x', 'var:x'])).toBe('[data-links~="var:x"]');
  });

  test('a token that could break the selector is left out', () => {
    expect(hotSelector(['var:a"]', 'var:ok', ''])).toBe('[data-links~="var:ok"]');
    expect(hotSelector(['x"]'])).toBe('');
    expect(hotSelector([])).toBe('');
  });
});
