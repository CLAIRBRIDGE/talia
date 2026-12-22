import { data, Evaluator, Lexer, Parser } from "@actions/expressions";

export function evaluate(binding: string, context: Record<string, unknown>) {
  const text = binding.trim();
  const expression = text.startsWith("$" + "{{") ? text.slice(3, -2) : text;
  const tokens = new Lexer(expression).lex().tokens;
  const tree = new Parser(tokens, Object.keys(context), []).parse();
  return new Evaluator(tree, JSON.parse(JSON.stringify(context), data.reviver)).evaluate().coerceString();
}
