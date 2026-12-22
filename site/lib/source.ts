import { llms, loader } from 'fumadocs-core/source';
import { metaSchema, pageSchema } from 'fumadocs-core/source/schema';
import { applyMdxPreset } from 'fumadocs-mdx/config';
import { defineDocs } from 'fumadocs-mdx/macro';
import rehypeKatex from 'rehype-katex';
import remarkMath from 'remark-math';
import { z } from 'zod';
import talia from '../../editor/textmate/talia.tmLanguage.json';
import { codeDark, codeLight } from './code-themes';
import { remarkFigures } from './remark-figures';
import { remarkReferences } from './remark-references';
import { remarkRepoLinks } from './remark-repo-links';
import { remarkTaliaName } from './remark-talia-name';
import { docsRoute } from './shared';
import taliaReport from './talia-report.tmLanguage.json';
import { remarkTitleFromHeading, titleFromHeading } from './title';

// The pages are the repo's own docs folders, read in place. They are plain Markdown
// without frontmatter: the title comes from the first `#` heading, which is then dropped from the body.
const docs = defineDocs({
  dir: '../docs',
  docs: {
    // .mdx for a page that holds a live figure: the website is the primary way to read the docs.
    files: ['learn/*.md', 'reference/*.md', 'development/*.md', 'learn/*.mdx', 'reference/*.mdx', 'development/*.mdx'],
    schema: (ctx) => pageSchema.extend({ title: z.string().default(titleFromHeading(ctx.source, ctx.path)) }),
    mdxOptions: applyMdxPreset({
      // remarkReferences is last: the headings have their ids and the table of contents is made before it cuts the page.
      remarkPlugins: (plugins) => [
        remarkRepoLinks,
        remarkTitleFromHeading,
        remarkMath,
        ...plugins,
        remarkTaliaName,
        remarkFigures,
        remarkReferences,
      ],
      // rehypeKatex runs before rehypeCode so math nodes are typeset rather than passed to Shiki.
      rehypePlugins: (plugins) => [rehypeKatex, ...plugins],
      rehypeCodeOptions: {
        langs: [talia as never, taliaReport as never],
        fallbackLanguage: 'text',
        themes: { light: codeLight as never, dark: codeDark as never },
      },
    }),
    postprocess: {
      includeProcessedMarkdown: true,
    },
  },
  meta: {
    files: [],
    schema: metaSchema,
  },
});

export const source = loader({
  baseUrl: docsRoute,
  source: docs.toFumadocsSource(),
  plugins: [],
});

export const docsLlms = llms(source, {
  renderPage: async (page) => `# ${page.data.title} (${page.url})

${await page.data.getText('processed')}`,
});
