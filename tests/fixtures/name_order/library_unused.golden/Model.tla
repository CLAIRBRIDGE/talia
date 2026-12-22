---------------- MODULE Model ----------------
EXTENDS Integers, Sequences, TLC

VARIABLES
\* @type: Int;
v_x
\* @type: <<Int>>;
vars == <<v_x>>

\* talia:functions:7:5
\* @type: (a -> b) => Set(b);
def_talia__functions__range(local_generated_30) ==
  {(IF Assert((local_generated_31 \in (DOMAIN local_generated_30)),
    "Talia talia:functions:7:41: map lookup key is absent")
    THEN (local_generated_30)[local_generated_31]
    ELSE (local_generated_30)[local_generated_31]) : local_generated_31 \in (DOMAIN local_generated_30)}

\* talia:functions:9:5
\* @type: (a -> b) => Bool;
def_talia__functions__is_injective(local_generated_32) ==
  (LET local_generated_107 == (DOMAIN local_generated_32)
  IN (\A local_generated_33 \in local_generated_107: (LET local_generated_108 == (IF Assert((local_generated_33 \in
    (DOMAIN local_generated_32)),
    "Talia talia:functions:10:32: map lookup key is absent")
    THEN (local_generated_32)[local_generated_33]
    ELSE (local_generated_32)[local_generated_33])
  IN (\A local_generated_34 \in local_generated_107: ((local_generated_108 =
  (IF Assert((local_generated_34 \in (DOMAIN local_generated_32)),
    "Talia talia:functions:10:43: map lookup key is absent")
    THEN (local_generated_32)[local_generated_34]
    ELSE (local_generated_32)[local_generated_34])) =>
  (local_generated_33 = local_generated_34))))))

\* talia:functions:17:1
\* @type: (Int, Int) => Int;
def_talia__functions__add_int(local_generated_37, local_generated_38) ==
  (local_generated_37 + local_generated_38)

\* talia:functions:65:5
\* @type: (a -> b, (c, b) => c, c) => c;
def_talia__functions__fold_function(local_generated_42, local_generated_43(_, _), local_generated_44) ==
  (LET RECURSIVE TaliaSetFold_83(_, _)
  TaliaSetFold_83(local_generated_79, local_generated_80) == (IF (local_generated_79 = {})
    THEN local_generated_80
    ELSE (LET local_generated_81 == (CHOOSE local_generated_82 \in local_generated_79: TRUE)
    IN TaliaSetFold_83((local_generated_79 \ {local_generated_81}),
    local_generated_43(local_generated_80, (local_generated_42)[local_generated_81]))))
  IN TaliaSetFold_83((DOMAIN local_generated_42), local_generated_44))

\* talia:functions:19:5
\* @type: (a -> Int) => Int;
def_talia__functions__sum(local_generated_45) ==
  def_talia__functions__fold_function(local_generated_45, def_talia__functions__add_int, 0)

\* talia:functions:23:5
\* @type: (a -> Int, Set(a)) => Int;
def_talia__functions__sum_on(local_generated_54, local_generated_55) ==
  (LET RECURSIVE TaliaSetFold_88(_, _)
  TaliaSetFold_88(local_generated_84, local_generated_85) == (IF (local_generated_84 = {})
    THEN local_generated_85
    ELSE (LET local_generated_86 == (CHOOSE local_generated_87 \in local_generated_84: TRUE)
    IN TaliaSetFold_88((local_generated_84 \ {local_generated_86}),
    def_talia__functions__add_int(local_generated_85,
    (IF Assert((local_generated_86 \in (DOMAIN local_generated_54)),
      "Talia talia:functions:24:3: map lookup key is absent")
      THEN (local_generated_54)[local_generated_86]
      ELSE 0)))))
  IN TaliaSetFold_88(local_generated_55, 0))

\* talia:functions:29:5
\* @type: (Int -> a, Int) => Seq(a);
def_talia__functions__to_list(local_generated_58, local_generated_59) ==
  [local_generated_89 \in (1 .. local_generated_59) |-> (local_generated_58)[(local_generated_89 -
  1)]]

\* talia:functions:52:5
\* @type: (Set(a), (b, a) => b, b) => b;
def_talia__functions__fold_set(local_generated_69, local_generated_70(_, _), local_generated_71) ==
  (LET RECURSIVE TaliaSetFold_94(_, _)
  TaliaSetFold_94(local_generated_90, local_generated_91) == (IF (local_generated_90 = {})
    THEN local_generated_91
    ELSE (LET local_generated_92 == (CHOOSE local_generated_93 \in local_generated_90: TRUE)
    IN TaliaSetFold_94((local_generated_90 \ {local_generated_92}),
    local_generated_70(local_generated_91, local_generated_92))))
  IN TaliaSetFold_94(local_generated_69, local_generated_71))

\* talia:functions:69:5
\* @type: (Set(a), (a) => Int) => Int;
def_talia__functions__sum_by(local_generated_72, local_generated_73(_)) ==
  (LET TaliaListOp_97(local_generated_95, local_generated_96) == (local_generated_95 +
  local_generated_73(local_generated_96))
  IN (LET RECURSIVE TaliaSetFold_102(_, _)
  TaliaSetFold_102(local_generated_98, local_generated_99) == (IF (local_generated_98 = {})
    THEN local_generated_99
    ELSE (LET local_generated_100 == (CHOOSE local_generated_101 \in local_generated_98: TRUE)
    IN TaliaSetFold_102((local_generated_98 \ {local_generated_100}),
    TaliaListOp_97(local_generated_99, local_generated_100))))
  IN TaliaSetFold_102(local_generated_72, 0)))

\* talia:functions:73:5
\* @type: (Seq(a), (b, a) => b, b) => b;
def_talia__functions__fold_list(local_generated_74, local_generated_75(_, _), local_generated_76) ==
  (LET local_generated_105 == (0 .. Len(local_generated_74))
  IN (LET TaliaListFold_104[local_generated_103 \in local_generated_105] == (IF (local_generated_103 =
    0)
    THEN local_generated_76
    ELSE local_generated_75((TaliaListFold_104)[(local_generated_103 - 1)],
    (local_generated_74)[local_generated_103]))
  IN (TaliaListFold_104)[Len(local_generated_74)]))

\* talia:functions:77:1
\* @type: (a) => a;
def_talia__functions__private_identity(local_generated_77) == local_generated_77

\* tests/fixtures/name_order/library_unused.tal:7:1
\* @type: Set(Str);
def_words == {"IF", "aq"}

\* tests/fixtures/name_order/library_unused.tal:8:1
\* @type: Int -> Str;
def_labels == (1 :> "IF" @@ 2 :> "aq")

\* tests/fixtures/name_order/library_unused.tal:9:1
\* @type: Int;
def_total == def_talia__functions__sum((1 :> 2 @@ 3 :> 4))

\* tests/fixtures/name_order/library_unused.tal:11:1
\* @type: Bool;
Init == ((v_x = 0))

\* tests/fixtures/name_order/library_unused.tal:12:1
\* @type: Bool;
Next == ((UNCHANGED v_x))

\* tests/fixtures/name_order/library_unused.tal:13:1
\* @type: Bool;
def_has_keyword == ("IF" \in def_words)

\* tests/fixtures/name_order/library_unused.tal:14:1
\* @type: Bool;
def_ranged == (def_talia__functions__range(def_labels) = def_words)

\* tests/fixtures/name_order/library_unused.tal:15:1
\* @type: Bool;
def_summed == (def_total = 6)

\* tests/fixtures/name_order/library_unused.tal:16:1
\* @type: Bool;
spec_main == ((Init /\ ([][Next]_vars)))

\* @type: Bool;
TaliaTypeOK == TRUE

=================================================
