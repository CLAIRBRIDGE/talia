EXTENDS Integers, Functions, TLC
def_total ==
  (LET local_generated_14 == {"a", "b"}
  IN (IF Assert((local_generated_14 \subseteq (DOMAIN v_values)),
    "Talia tests/fixtures/parity/native-map-sum.tal:15:17: map lookup key is absent")
    THEN FoldFunctionOnSet(+, 0, v_values, local_generated_14)
    ELSE 0))
