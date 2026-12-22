import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { applyMdxPreset } from 'fumadocs-mdx/config';
import { defineCollections } from 'fumadocs-mdx/macro';
import { z } from 'zod';
import talia from '../../editor/textmate/talia.tmLanguage.json';
import { codeDark, codeLight } from './code-themes';
import { remarkTaliaName } from './remark-talia-name';

/* The tour at /learn: one folder per lesson under content/learn, named NN-slug so the folders sort in lesson order.
     index.md        the lesson text, with a `title` in its frontmatter
     model.tal       the starting code, loaded into the editor
     solution.tal    optional: what "Show solution" loads
   The .tal and .json files are read at build time, so they are never compiled as content. */

const lessons = defineCollections({
  type: 'doc',
  dir: 'content/learn',
  files: ['*/index.md'],
  schema: z.object({
    title: z.string(),
    /** The lesson's text is not final yet. Shown as a note in development. */
    draft: z.boolean().default(false),
  }),
  mdxOptions: applyMdxPreset({
    remarkPlugins: (plugins) => [...plugins, remarkTaliaName],
    rehypeCodeOptions: {
      langs: [talia as never],
      fallbackLanguage: 'text',
      themes: { light: codeLight as never, dark: codeDark as never },
    },
  }),
});

const ROOT = path.join(process.cwd(), 'content/learn');

export type LessonFiles = {
  model: string;
  solution: string | null;
};

export type Lesson = (typeof lessons.entries)[number] & { slug: string; folder: string; index: number };

/** The lessons in order. The slug drops the NN- prefix, so lessons can be renumbered without changing URLs. */
export function getLessons(): Lesson[] {
  return lessons.entries
    .map((l) => {
      const folder = l.info.path.split('/')[0];
      return { ...l, folder, slug: folder.replace(/^\d+-/, '') };
    })
    .sort((a, b) => a.folder.localeCompare(b.folder))
    .map((l, index) => ({ ...l, index }));
}

export function getLesson(slug: string | undefined) {
  const all = getLessons();
  return slug === undefined ? all[0] : all.find((l) => l.slug === slug);
}

const read = (folder: string, name: string) => {
  const file = path.join(ROOT, folder, name);
  return existsSync(file) ? readFileSync(file, 'utf8') : null;
};

export function getLessonFiles(lesson: Lesson): LessonFiles {
  const model = read(lesson.folder, 'model.tal');
  if (model === null) throw new Error(`content/learn/${lesson.folder} has no model.tal`);
  return { model, solution: read(lesson.folder, 'solution.tal') };
}

/** Lessons still to write, shown greyed out in the menu in development only (like the docs sidebar's planned pages).
    Draft outline. */
export const PLANNED_LESSONS = [
  'Many of one thing',
  'Parameters and scenarios',
  'Runs that never end',
  'Fairness',
  'Functions and let',
  'Messages and case',
];
