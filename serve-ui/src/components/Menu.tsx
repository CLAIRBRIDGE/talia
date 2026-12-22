import { type KeyboardEvent, useEffect, useLayoutEffect, useRef, useState } from 'react';

/* A native select opens the system menu in most browsers, so the page draws its own. The popover gives it the top
   layer and outside-click closing. */

/** An option with `disabled` cannot be chosen, and shows that text as the reason. */
export type MenuOption = { value: string; text: string; disabled?: string };

type Props = {
  label: string;
  options: MenuOption[];
  value: string;
  onChange: (next: string) => void;
};

/** Keeps an open list on the screen, above its anchor if it does not fit below, and focuses the current item. */
function settle(popup: HTMLElement, anchorTop: number, options: MenuOption[], value: string) {
  const box = popup.getBoundingClientRect();
  if (box.right > innerWidth - 8) popup.style.left = `${Math.max(8, innerWidth - box.width - 8)}px`;
  if (box.left < 8) {
    popup.style.left = '8px';
    popup.style.right = 'auto';
  }
  if (box.bottom > innerHeight - 8) {
    popup.style.top = `${Math.max(8, anchorTop - box.height - 4)}px`;
  }
  const items = popup.querySelectorAll<HTMLElement>('.menu-item');
  const at = options.findIndex((item) => item.value === value);
  const open = [...items].find((item) => item.getAttribute('aria-disabled') !== 'true');
  (items[at] || open || items[0])?.focus();
}

function MenuList({
  listRef,
  label,
  options,
  value,
  choose,
  close,
}: Props & {
  listRef: { current: HTMLDivElement | null };
  choose: (next: string) => void;
  close: (refocus: boolean) => void;
}) {
  const onKey = (event: KeyboardEvent) => {
    event.stopPropagation();
    const items = [...(listRef.current as HTMLDivElement).querySelectorAll<HTMLElement>('.menu-item')];
    const at = items.indexOf(document.activeElement as HTMLElement);
    const moves: Record<string, number> = {
      ArrowDown: Math.min(at + 1, items.length - 1),
      ArrowUp: Math.max(at - 1, 0),
      Home: 0,
      End: items.length - 1,
    };
    const move = moves[event.key];
    if (move !== undefined) {
      event.preventDefault();
      items[move]?.focus();
      return;
    }
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      const option = options[at];
      if (option && !option.disabled) choose(option.value);
      return;
    }
    if (event.key === 'Escape') {
      event.preventDefault();
      close(true);
      return;
    }
    if (event.key === 'Tab') {
      close(false);
      return;
    }
    if (event.key.length === 1) {
      const found = options.findIndex((item) => item.text.toLowerCase().startsWith(event.key.toLowerCase()));
      if (found >= 0) items[found]?.focus();
    }
  };
  return (
    <div
      ref={listRef}
      className="menu-list"
      popover="auto"
      role="listbox"
      aria-label={label}
      onKeyDown={onKey}
    >
      {options.map((item) => (
        <div
          key={item.value}
          className="menu-item"
          role="option"
          tabIndex={-1}
          aria-selected={item.value === value ? 'true' : 'false'}
          aria-disabled={item.disabled ? 'true' : undefined}
          onClick={() => {
            if (!item.disabled) choose(item.value);
          }}
        >
          {item.text}
          {item.disabled && <small className="menu-reason">{item.disabled}</small>}
        </div>
      ))}
    </div>
  );
}

export function Menu({ label, options, value, onChange }: Props) {
  const button = useRef<HTMLButtonElement>(null);
  const list = useRef<HTMLDivElement>(null);
  const [open, setOpen] = useState(false);
  const current = options.find((item) => item.value === value);
  // The popover events reach the latest options through this, without listening again on each render.
  const latest = useRef({ options, value });
  latest.current = { options, value };

  useEffect(() => {
    const trigger = button.current as HTMLButtonElement;
    const popup = list.current as HTMLDivElement;
    trigger.popoverTargetElement = popup;
    const beforeToggle = (event: Event) => {
      if ((event as ToggleEvent).newState !== 'open') return;
      const box = trigger.getBoundingClientRect();
      popup.style.minWidth = `${box.width}px`;
      if (trigger.closest('.rail')) {
        popup.style.left = 'auto';
        popup.style.right = `${innerWidth - box.right}px`;
      } else {
        popup.style.left = `${box.left}px`;
      }
      popup.style.top = `${box.bottom + 4}px`;
    };
    const toggle = (event: Event) => {
      const isOpen = (event as ToggleEvent).newState === 'open';
      setOpen(isOpen);
      if (!isOpen) return;
      settle(popup, trigger.getBoundingClientRect().top, latest.current.options, latest.current.value);
    };
    popup.addEventListener('beforetoggle', beforeToggle);
    popup.addEventListener('toggle', toggle);
    return () => {
      popup.removeEventListener('beforetoggle', beforeToggle);
      popup.removeEventListener('toggle', toggle);
    };
  }, []);

  const close = (refocus: boolean) => {
    list.current?.hidePopover();
    if (refocus) button.current?.focus();
  };
  const choose = (next: string) => {
    close(true);
    if (next !== value) onChange(next);
  };

  return (
    <span className="menu">
      <button
        ref={button}
        className="menu-button"
        type="button"
        aria-haspopup="listbox"
        aria-expanded={open ? 'true' : 'false'}
        aria-label={`${label}: ${current?.text ?? ''}`}
        onKeyDown={(event) => {
          if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
            event.preventDefault();
            event.stopPropagation();
            list.current?.showPopover();
          }
        }}
      >
        {current?.text ?? ''}
      </button>
      <MenuList
        listRef={list}
        label={label}
        options={options}
        value={value}
        onChange={onChange}
        choose={choose}
        close={close}
      />
    </span>
  );
}

/** The same list, opened by an element that is not a button: a name drawn on the canvas. It opens when it mounts. */
export function PopupMenu({
  anchor,
  label,
  options,
  value,
  onChange,
  onClose,
}: Props & { anchor: Element; onClose: () => void }) {
  const list = useRef<HTMLDivElement>(null);

  useLayoutEffect(() => {
    const popup = list.current as HTMLDivElement;
    const box = anchor.getBoundingClientRect();
    popup.style.minWidth = `${box.width}px`;
    popup.style.left = `${box.left}px`;
    popup.style.top = `${box.bottom + 4}px`;
    const toggle = (event: Event) => {
      if ((event as ToggleEvent).newState === 'closed') onClose();
    };
    popup.addEventListener('toggle', toggle);
    popup.showPopover();
    settle(popup, box.top, options, value);
    return () => popup.removeEventListener('toggle', toggle);
    // It opens once, on the options it was opened with.
  }, []);

  const close = (refocus: boolean) => {
    list.current?.hidePopover();
    if (refocus) (anchor as SVGElement).focus();
  };
  const choose = (next: string) => {
    close(true);
    if (next !== value) onChange(next);
  };

  return (
    <MenuList
      listRef={list}
      label={label}
      options={options}
      value={value}
      onChange={onChange}
      choose={choose}
      close={close}
    />
  );
}
