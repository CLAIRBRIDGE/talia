import type { Folder, Item, Node, Root, Separator } from 'fumadocs-core/page-tree';
import { DocsLayout } from 'fumadocs-ui/layouts/docs';
import 'katex/dist/katex.min.css';
import { DocsNavMark } from '@/components/docs/docs-nav-mark';
import { DocsDrawerA11y } from '@/components/docs/drawer-a11y';
import { DocsSidebarFolder } from '@/components/docs/sidebar-folder';
import { DiscordIcon } from '@/components/icons/discord';
import { GithubIcon } from '@/components/icons/github';
import { ReadingTransition } from '@/components/reading-transition';
import { GITHUB_URL, SiteNav, SiteNavLinks } from '@/components/site-nav';
import { withTaliaName } from '@/components/talia-name';
import { baseOptions } from '@/lib/layout.shared';
import { DISCORD_URL } from '@/lib/shared';
import { source } from '@/lib/source';

/* The docs sidebar, by what the reader is doing: Start here, Concepts, Workflow, Checking and scaling (open by
   default), then Reference and Development (collapsed by default).
   The docs folders have no meta files, so the order and short sidebar labels live here; each page keeps its full
   title as its heading. URLs still follow the files (/docs/learn/..., /docs/reference/...).
   An entry is one of:
   - `page`: a docs page, by path. A page that the docs copy lacks stops the build.
   - `href`: a page outside the docs. None today: the tour at /learn is reached from the top nav and from Why Talia.
   - `separator`: a sub-group label inside a collapsible folder (for example inside Reference).
   - none of these: a planned page. Shown greyed out in development only, so the outline can be reviewed; never built.
   Not in the sidebar: reference/layout, reference/optimizations, and reference/release-procedure.
   They still build at their URLs and stay reachable by direct link. */
type Entry = { label: string; page?: string; href?: string; separator?: true };
type Group = { name: string; defaultOpen: boolean; entries: Entry[] };

const NAV: Group[] = [
  {
    name: 'Start here',
    defaultOpen: true,
    entries: [
      { label: 'Why Talia', page: 'learn/why-talia' },
      { label: 'Install', page: 'reference/install' },
      { label: 'Your first model', page: 'learn/tutorial' },
      { label: 'Migrate to Talia', page: 'learn/migrate' },
    ],
  },
  {
    name: 'Concepts',
    defaultOpen: true,
    entries: [
      { label: 'States and actions', page: 'learn/states-and-actions' },
      { label: 'Properties', page: 'learn/properties' },
      { label: 'Fairness', page: 'learn/fairness' },
      { label: 'Read a counterexample', page: 'learn/read-a-counterexample' },
      { label: 'Hidden assumptions', page: 'learn/hidden-assumptions' },
      { label: 'How checking works', page: 'learn/how-checking-works' },
    ],
  },
  {
    name: 'Language and libraries',
    defaultOpen: true,
    entries: [
      { label: 'Language', page: 'reference/language' },
      { label: 'Types, functions, and recursion', page: 'reference/functions-and-types' },
      { label: 'Processes, modules, and refinement', page: 'reference/modules-and-refinement' },
      { label: 'Built-in functions', page: 'reference/builtins' },
      { label: 'Standard libraries', page: 'reference/libraries' },
    ],
  },
  {
    name: 'Working with Talia',
    defaultOpen: true,
    entries: [
      { label: 'Set up your editor', page: 'learn/set-up-your-editor' },
      { label: 'Set up your agent', page: 'learn/set-up-your-agent' },
      { label: 'Use the workbench', page: 'learn/use-the-workbench' },
      { label: 'Projects and dependencies', page: 'learn/projects-and-dependencies' },
      { label: 'Check in CI', page: 'learn/check-in-ci-and-with-agents' },
    ],
  },
  {
    name: 'Checking and scaling',
    defaultOpen: true,
    entries: [
      { label: 'Engines', page: 'learn/native-exploration' },
      { label: 'Symbolic and inductive checks', page: 'learn/symbolic-checking' },
      { label: 'Scale up a model', page: 'learn/scale-up-a-model' },
      { label: 'Export to TLA+', page: 'learn/export-to-tla' },
    ],
  },
  {
    name: 'Reference',
    defaultOpen: false,
    entries: [
      { label: 'Semantics and grammar', separator: true },
      { label: 'Semantics', page: 'reference/semantics' },
      { label: 'Grammar', page: 'reference/grammar' },
      { label: 'Tools and formats', separator: true },
      { label: 'CLI', page: 'reference/cli' },
      { label: 'Check options and tuning', page: 'reference/check-options' },
      { label: 'JSON formats', page: 'reference/report-format' },
      { label: 'Browser wasm API', page: 'reference/wasm' },
      { label: 'Lean certification', page: 'reference/certification' },
      { label: 'Limits and policy', separator: true },
      { label: 'TLA+ import (experimental)', page: 'reference/tla-import' },
      { label: 'Compatibility', page: 'reference/compatibility' },
      { label: 'Known limits', page: 'reference/known-limits' },
    ],
  },
  {
    name: 'Development',
    defaultOpen: false,
    entries: [
      { label: 'Contributing', page: 'development/contributing' },
      { label: 'Pull requests', page: 'development/pull-requests' },
      { label: 'Architecture', page: 'development/architecture' },
      { label: 'Testing and releases', page: 'development/testing-and-releases' },
      { label: 'Lean proofs', page: 'development/lean-proofs' },
      { label: 'Roadmap', page: 'development/roadmap' },
      { label: 'Changelog', page: 'development/changelog' },
    ],
  },
];

const PREVIEW_PLANNED = process.env.NODE_ENV === 'development';

function entryNode(entry: Entry, index: number): (Item | Separator)[] {
  if (entry.separator) {
    return [
      {
        type: 'separator',
        name: (
          <span key="sublabel" className="t-sidebar-sublabel">
            {entry.label}
          </span>
        ),
      },
    ];
  }
  if (entry.href) {
    return [
      {
        type: 'page',
        name: (
          <span key="label" className="t-sidebar-label">
            {withTaliaName(entry.label)}
          </span>
        ),
        url: entry.href,
      },
    ];
  }
  if (!entry.page) {
    if (!PREVIEW_PLANNED) return [];
    return [
      {
        type: 'page',
        name: (
          <span key="label" className="t-sidebar-label opacity-45">
            {withTaliaName(entry.label)} <span className="text-[12px] italic">planned</span>
          </span>
        ),
        url: `/docs#planned-${index}-${entry.label.toLowerCase().replace(/\W+/g, '-')}`,
      },
    ];
  }
  const page = source.getPage(entry.page.split('/'));
  if (!page) throw new Error(`The docs nav names ${entry.page}, which is not a docs page.`);
  return [
    {
      type: 'page',
      name: (
        <span key="label" className="t-sidebar-label">
          {withTaliaName(entry.label)}
        </span>
      ),
      url: page.url,
    },
  ];
}

function outline(): Root {
  let index = 0;
  const children: Node[] = NAV.map(
    (section): Folder => ({
      type: 'folder',
      name: section.name,
      defaultOpen: section.defaultOpen,
      children: section.entries.flatMap((entry) => entryNode(entry, index++)),
    }),
  );
  return { name: 'Docs', children };
}

/* The site's top nav stays on the docs. From md up it sits above the Fumadocs layout as its banner,
   sticky, and --fd-banner-height moves the sticky sidebar and outline down by its 4rem; the sidebar drops its own
   logo row and foot (app/global.css). On a phone there is one bar, Fumadocs' own: logo, Docs and Learn, search and
   the menu; GitHub and Discord are in the menu drawer. */
export default function Layout({ children }: LayoutProps<'/docs'>) {
  const base = baseOptions();
  return (
    <div className="md:[--fd-banner-height:4rem]">
      <ReadingTransition />
      <SiteNav variant="docs" />
      <DocsLayout
        tree={outline()}
        {...base}
        nav={{ ...base.nav, children: <SiteNavLinks /> }}
        links={[
          {
            type: 'icon',
            label: 'Talia on GitHub',
            text: 'Talia on GitHub',
            icon: <GithubIcon />,
            url: GITHUB_URL,
            external: true,
          },
          {
            type: 'icon',
            label: 'Talia on Discord',
            text: 'Talia on Discord',
            icon: <DiscordIcon />,
            url: DISCORD_URL,
            external: true,
          },
        ]}
        sidebar={{ collapsible: false, components: { Folder: DocsSidebarFolder } }}
      >
        <DocsNavMark />
        <DocsDrawerA11y />
        {children}
      </DocsLayout>
    </div>
  );
}
