/** Curated aliases by docs route to improve search recall and title-first ranking. */
export const SEARCH_ALIASES: Record<string, string[]> = {
  '/docs/reference/install': ['install', 'installation', 'setup', 'download', 'binary', 'curl', 'build from source'],
  '/docs/learn/tutorial': ['tutorial', 'quickstart', 'getting started', 'first model'],
  '/docs/learn/why-talia': ['why talia', 'overview', 'introduction'],
  '/docs/learn/set-up-your-agent': ['agent', 'mcp', 'skills', 'claude', 'codex', 'cursor', 'talia mcp'],
  '/docs/learn/set-up-your-editor': ['editor', 'lsp', 'neovim', 'lazyvim', 'vscode', 'talia lsp'],
  '/docs/learn/use-the-workbench': ['workbench', 'serve', 'talia serve', 'ui', 'browser'],
  '/docs/learn/projects-and-dependencies': ['projects', 'dependencies', 'talia.toml', 'talia init', 'talia add'],
  '/docs/learn/migrate': ['migrate', 'migration', 'tla+', 'quint'],
  '/docs/reference/cli': ['cli', 'command line', 'commands', 'subcommands'],
  '/docs/reference/check-options': ['options', 'flags', 'tuning', 'disable-opt', 'memory-limit'],
  '/docs/reference/language': ['language', 'syntax', 'actions', 'state', 'spec'],
  '/docs/reference/report-format': ['json', 'report', 'schema', 'talia-check-v1'],
  '/docs/reference/known-limits': ['limits', 'known limits', 'limitations'],
  '/docs/reference/tla-import': ['tla import', 'import', 'tla+ import'],
  '/docs/reference/wasm': ['wasm', 'webassembly', 'browser'],
  '/docs/reference/certification': ['lean', 'certify', 'certification', 'proof'],
};
