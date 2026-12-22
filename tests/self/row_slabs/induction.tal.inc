
derived induction_domains =
  all w in workers {
    (open_slab[w] == none || open_slab[w] in slabs) &&
    (memo_row[w] == none || memo_row[w] in rows) &&
    (memo_key[w] == none || memo_key[w] in heap_addresses) &&
    (heap_owner[w] == none || heap_owner[w] in heap_addresses) &&
    (map_slot[w] == none || map_slot[w] in slabs) &&
    (rollover_survivor[w] == none || rollover_survivor[w] in rows)
  } && all r in rows { row_slab[r] == none || row_slab[r] in slabs }

derived induction_row_links =
  all r in rows {
    (row_initialized[r] || row_published[r]) => row_slab[r] in slabs
  } && all h in handles {
    (holder[h] != none => row_published[h // 2]) &&
    (clone_target[h] == none || (
      clone_target[h] in handles && clone_target[h] // 2 == h // 2
    ))
  } && all w in workers {
    if memo_row[w] == none { True } else {
      row_published[memo_row[w]] && memo_key[w] in heap_addresses
    }
  }

derived induction_mapping =
  all w in workers {
    if map_phase[w] == Idle {
      map_slot[w] == none
    } else {
      if map_slot[w] in slabs {
        open_slab[w] == none &&
        slab_state[map_slot[w]] == Free && generation[map_slot[w]] < 2 &&
        all v in workers { v == w || map_slot[v] != map_slot[w] }
      } else { False }
    }
  } && all s in slabs {
    set.size({w in workers | open_slab[w] == s}) ==
      (if slab_state[s] == Open { 1 } else { 0 })
  } && mapped_count == set.size({s in slabs |
    slab_state[s] == Open || slab_state[s] == Closed || slab_state[s] == Pending
  })

derived induction_owner_lifetimes =
  all w in workers { settle_started[w] => heap_owner[w] in heap_addresses } &&
  all s in slabs {
    (slab_state[s] != Free => generation[s] > 0) &&
    (slab_state[s] != Open && slab_state[s] != Closed => owned(s) == 0)
  }

invariant strengthened_reference_counts {
  if induction_domains {
    induction_row_links && induction_mapping && induction_owner_lifetimes &&
    all s in slabs { header_count[s] == owned(s) }
  } else { False }
}

spec reference_counts_induction {
  check strengthened_reference_counts
  run release_profile
}
