# SpecifyingSystems-Composing port notes

- Layout: APChannel and APHourClock are independent specs with different state, and a model has one `init` and one `step`, so each is its own entry file (`model.tal`, `ap_hour_clock.tal`), one scenario per .cfg. `port.json` "upstream_config" is the first model, and "models" lists both.
- APChannel: the record variable `chan` (Channel.tla line 4) is split into `chan_val`, `chan_rdy`, `chan_ack`, with `0..1` ranges for rdy and ack. The range holds because `1 - @` stays in {0, 1} (Channel.tla lines 13-19). `Init` (lines 9-10: TypeInvariant and ack = rdy) is the `choose` over data and rdy. The data values "d1_OF_DATUM", "d2_OF_DATUM" (APChannel.tla line 25) are enum constructors D1, D2.
- APHourClock: `HC` has no fairness, so none is declared. The Apalache `@type` annotations (APChannel.tla lines 9, 13; APHourClock.tla line 12) have no Talia counterpart.
- `THEOREM` lines (Channel.tla line 22, HourClock.tla line 8) are proof statements and are not ported. The *_proof modules are skipped.
