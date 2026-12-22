/* The Talia name set inline in the surrounding font, the way \LaTeX is: a small capital A raised under
   the T, a capital I dropped below the line. Every capital after the T is drawn by CSS (::before), so
   copying or searching the text gives "Talia": the real lowercase letters stay in the DOM, visually
   hidden. For the drawn logo use the wordmark SVG instead. */
export function TaliaName() {
  return (
    <span className="t-name">
      T
      <span className="t-name-a">
        <span className="t-name-src">a</span>
      </span>
      <span className="t-name-l">
        <span className="t-name-src">l</span>
      </span>
      <span className="t-name-i">
        <span className="t-name-src">i</span>
      </span>
      <span className="t-name-end">
        <span className="t-name-src">a</span>
      </span>
    </span>
  );
}

/** A plain title with each "Talia" set as <TaliaName />: for docs titles and sidebar entries, which come from
    Markdown as plain strings. */
export function withTaliaName(text: string) {
  const parts = text.split(/\bTalia\b/);
  if (parts.length === 1) return text;
  // One span: the sidebar lays its item out as a flex row with a gap, which would space out loose text and the name.
  return (
    <span>
      {/* biome-ignore lint/suspicious/noArrayIndexKey: a fixed split of a static title; the parts never reorder. */}
      {parts.flatMap((part, i) => (i === 0 ? [part] : [<TaliaName key={i} />, part]))}
    </span>
  );
}
