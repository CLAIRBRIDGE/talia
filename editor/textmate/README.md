# TextMate grammar for Talia

`talia.tmLanguage.json` is a TextMate grammar for Talia (`.tal` files). Its scope name is `source.talia`. It is one self-contained JSON file. It includes no other grammar. The scope names are the standard ones (`keyword.control`, `keyword.operator`, `constant.language`, `string.quoted.double`, `comment.line.number-sign`, `entity.name.type`), so each theme colours it.

`example.tal` is a small model that uses each kind of construct. It is a real model: `talia check editor/textmate/example.tal` accepts it. Use it to look at a highlighter's output.

## Use it with Shiki

Shiki names the language from the `name` field of the file (`talia`).

```ts
import { readFileSync } from 'node:fs'
import { createHighlighter } from 'shiki'

const talia = JSON.parse(readFileSync('editor/textmate/talia.tmLanguage.json', 'utf8'))

const highlighter = await createHighlighter({
  langs: [talia],
  themes: ['vitesse-light'],
})

const html = highlighter.codeToHtml(source, { lang: 'talia', theme: 'vitesse-light' })
```

## Use it elsewhere

Any tool that reads TextMate grammars can take the same file: a VS Code extension of your own (put the file in the `grammars` entry of `contributes` in `package.json`, with `language` `talia`, `scopeName` `source.talia`), GitHub Linguist, or another editor. The Neovim support of this project is separate: see `../lazyvim/`.

## What is not promised

- The project publishes no VS Code extension.
- The file was not checked in every highlighter. A regular-expression grammar is approximate.
- Some words are keywords only in one position, so the grammar guesses from the text near the word: `enabled`, `pick`, `all`, `any`, `maps`, `strong`, `on`, `tracks`, `start`, and, at the start of a line, `run`, `allow`, `expect`, `constraint`, `view`, `check`, `process`. A variable with one of these names can be coloured as a keyword in rare cases (for example `pick` before a name on the same line).
- It does not look at types. A name in a type position is not coloured as a type, only a capitalised word is.
- A multi-line expression is read one line at a time.

## How the test keeps it in step

The test `textmate_grammar_is_valid_and_agrees_with_the_parser_grammar` (in `tests/it/parser/textmate.rs`) reads the JSON file. It checks that:

1. the file is valid JSON with the keys `name`, `scopeName`, `fileTypes`, `patterns` and `repository`;
2. each word of the language (read from `grammar/talia.pest`) is in a `match` pattern;
3. no pattern has a keyword that the language does not have. The named constant `PATTERN_EXCEPTIONS` in the test lists the exceptions, each with its reason.

When you add a keyword to `grammar/talia.pest`, the test fails until you add the word to this file.
