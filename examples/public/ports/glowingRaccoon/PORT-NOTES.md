# glowingRaccoon port notes

Entry files: model.tal (clean.tla; APclean.cfg and clean.cfg), stages.tal (stages.tla; APstages.cfg
and stages.cfg), product.tal (product.tla; product.cfg). Each is validated as its own entry. The
three specs have different state, so they cannot share one model. model.tal is the clean model.

- `tee` and `stage` stay strings. `\in Nat` becomes `>= 0` in `type_ok`.
- APclean.tla / APstages.tla only add Apalache type annotations via INSTANCE, so they are scenarios
  `ap_clean` / `ap_stages` of the same model. A scenario cannot select properties, so `ap_clean`
  also checks `preservation_property` (clean.cfg only) and `ap_stages` also checks the clean
  refinement and `primer_depleted` (stages.cfg only). Both hold in the TLA+ models.
- No clean model checks clean.tla `primerDepleted == <>(primer = 0)`, and it does not hold
  without fairness, so model.tal omits it. stages.tla and product.tla define it as
  `cleanInstance!primerDepleted` / `stagesInstance!primerDepleted`, which is the same formula on their
  own `primer` under the identity mapping, so `primer_depleted` is stated directly there.
- stages.tal imports model.tal as the abstract `clean` (`inst clean_instance = model(...) maps`,
  `refines clean_instance` = `cleanSpec`).
- product.tal refines `stages_core.tal`, a copy of stages.tal without `clean_instance`, scenarios
  and the temporal property. Instantiating stages.tal itself from product.tal fails (see blocker 1).
- `sumList(templates)` etc. in the product-to-stages mapping are written as sums. A `derived`
  value (documented as allowed in `maps`) fails validation with "translation invariant: a source
  value expression reads primed state" (blocker 2), and a `sum_list(...)` call with a state-reading
  argument is rejected as an ambiguous prime. The sums are the same value as `sumList`.
- Scenario `product_cfg` is not named `product`, which would clash with the state `product`.
- Deadlock checking: clean.cfg and APclean.cfg leave it on; stages, APstages and product use
  `allow Deadlock` (CHECK_DEADLOCK FALSE).
- `talia check ENTRY --max-millis 25000` gives 63 states (`model.tal`, scenarios `clean` and `ap_clean`), 83 (`stages.tal`) and 305 (`product.tal`), the manifest counts; `model.tal` shows no failed job.
