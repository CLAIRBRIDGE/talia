/* Theme-matched real captures of `talia serve` (docs/learn/use-the-workbench.mdx). */
export function WorkbenchShot({
  name,
  alt,
  caption,
  width = 1440,
  height = 860,
}: {
  name: string;
  alt: string;
  caption?: string;
  width?: number;
  height?: number;
}) {
  return (
    <figure className="not-prose my-6">
      {/* biome-ignore lint/performance/noImgElement: static captures in public/workbench/ */}
      <img
        src={`/workbench/${name}-light.png`}
        alt={alt}
        width={width}
        height={height}
        className="t-theme-light block w-full rounded-[2px] border border-(--rule)"
      />
      {/* biome-ignore lint/performance/noImgElement: static captures in public/workbench/ */}
      <img
        src={`/workbench/${name}-dark.png`}
        alt={alt}
        width={width}
        height={height}
        className="t-theme-dark block w-full rounded-[2px] border border-(--rule)"
      />
      {caption ? <figcaption className="mt-2 text-[13.5px] text-(--muted)">{caption}</figcaption> : null}
    </figure>
  );
}
