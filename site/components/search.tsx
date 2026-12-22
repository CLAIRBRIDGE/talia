'use client';
import { type SearchResultItem, useStaticSearch } from 'fumadocs-core/search/client';
import {
  SearchDialog,
  SearchDialogClose,
  SearchDialogContent,
  SearchDialogHeader,
  SearchDialogIcon,
  SearchDialogInput,
  SearchDialogList,
  SearchDialogOverlay,
  type SharedProps,
} from 'fumadocs-ui/components/dialog/search';
import { useI18n } from 'fumadocs-ui/contexts/i18n';
import { useMemo } from 'react';
import { SEARCH_ALIASES } from '@/lib/search-aliases';

function normalize(text: string): string {
  return text
    .toLowerCase()
    .replace(/[^a-z0-9+]+/g, ' ')
    .trim();
}

function pageSlug(url: string): string {
  const clean = url.split('#')[0].replace(/\/+$/, '');
  return normalize(clean.slice(clean.lastIndexOf('/') + 1));
}

function scoreGroup(group: SearchResultItem[], q: string): number {
  const head = group[0];
  if (head.type === 'table') return 0;
  const url = head.url.split('#')[0];
  const title = normalize(head.content);
  const slug = pageSlug(url);
  const aliases = (SEARCH_ALIASES[url] ?? []).map(normalize);
  const words = title.split(' ').filter(Boolean);

  let score = 0;
  if (title === q || slug === q || aliases.includes(q)) score += 1000;
  else if (
    title.startsWith(q) ||
    slug.startsWith(q) ||
    aliases.some((a) => a.startsWith(q)) ||
    words.some((w) => w.startsWith(q))
  ) {
    score += 700;
  } else if (title.includes(q) || slug.includes(q) || aliases.some((a) => a.includes(q))) {
    score += 400;
  }

  for (const item of group.slice(1)) {
    if (item.type !== 'heading') continue;
    const h = normalize(item.content);
    if (h === q) {
      score += 250;
      break;
    }
    if (h.startsWith(q) || h.includes(q)) {
      score += 150;
      break;
    }
  }

  if (url.startsWith('/docs/learn/') || url.startsWith('/docs/reference/')) score += 20;
  return score;
}

function rankItems(items: SearchResultItem[], rawQuery: string): SearchResultItem[] {
  const q = normalize(rawQuery);
  if (!q || items.length < 2) return items;

  const groups: { items: SearchResultItem[]; score: number; index: number }[] = [];
  for (const item of items) {
    if (item.type === 'page' || groups.length === 0) {
      groups.push({ items: [item], score: 0, index: groups.length });
    } else {
      groups[groups.length - 1].items.push(item);
    }
  }
  for (const g of groups) g.score = scoreGroup(g.items, q);
  groups.sort((a, b) => b.score - a.score || a.index - b.index);
  return groups.flatMap((g) => g.items);
}

export default function DefaultSearchDialog(props: SharedProps) {
  const { locale } = useI18n(); // (optional) for i18n
  const search = useStaticSearch({
    locale,
  });

  const rankedData = useMemo(() => {
    if (!search.data) return search.data;
    return { ...search.data, items: rankItems(search.data.items, search.data.query) };
  }, [search.data]);

  return (
    <SearchDialog {...search} data={rankedData} {...props}>
      <SearchDialogOverlay />
      <SearchDialogContent>
        <SearchDialogHeader>
          <SearchDialogIcon />
          <SearchDialogInput />
          <SearchDialogClose />
        </SearchDialogHeader>
        <SearchDialogList />
      </SearchDialogContent>
    </SearchDialog>
  );
}
