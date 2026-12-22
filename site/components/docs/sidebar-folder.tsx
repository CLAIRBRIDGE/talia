'use client';

import type { Folder } from 'fumadocs-core/page-tree';
import { SidebarFolder, SidebarFolderContent, SidebarFolderTrigger } from 'fumadocs-ui/components/sidebar/base';
import { useTreePath } from 'fumadocs-ui/contexts/tree';
import type { ReactNode } from 'react';

/* A folder of the docs sidebar (app/docs/layout.tsx). It is the folder that the docs layout draws, with one
   difference: the links of a closed folder stay in the HTML, hidden. The layout's own folder leaves them out, so a
   reader without scripts, a crawler and the link check found no link to a reference page on the other pages.
   The class names are those of the layout's folder (fumadocs-ui, layouts/docs/slots/sidebar), which it does not
   export. */
const TRIGGER =
  'relative flex flex-row items-center gap-2 rounded-lg p-2 text-start text-fd-muted-foreground wrap-anywhere [&_svg]:size-4 [&_svg]:shrink-0 transition-colors hover:bg-fd-accent/50 hover:text-fd-accent-foreground/80 hover:transition-none w-full';
const CONTENT =
  "relative flex flex-col gap-0.5 pt-0.5 before:content-[''] before:absolute before:w-px before:inset-y-1 before:bg-fd-border before:inset-s-2.5";

export function DocsSidebarFolder({ item, children }: { item: Folder; children: ReactNode }) {
  const path = useTreePath();
  return (
    <SidebarFolder collapsible={item.collapsible} active={path.includes(item)} defaultOpen={item.defaultOpen}>
      <SidebarFolderTrigger className={TRIGGER} style={{ paddingInlineStart: 'calc(2 * var(--spacing))' }}>
        {item.icon}
        {item.name}
      </SidebarFolderTrigger>
      <SidebarFolderContent className={CONTENT} keepMounted>
        {children}
      </SidebarFolderContent>
    </SidebarFolder>
  );
}
