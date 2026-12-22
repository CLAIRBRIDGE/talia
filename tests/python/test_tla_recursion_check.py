import json
from pathlib import Path
import tempfile
import unittest

from scripts.tlc.check_tla_recursion import build, compare


MODULE = r"""---- MODULE Model ----
VARIABLE x
\* talia:functions:11:1
fold(s) ==
  LET RECURSIVE TaliaSetFold_137(_, _)
  TaliaSetFold_137(a, b) == IF a = {} THEN b ELSE TaliaSetFold_137(a \ {CHOOSE y \in a : TRUE}, b)
  IN TaliaSetFold_137(s, 0)
hoisted ==
  LET RECURSIVE TaliaSetFold_140(_, _)
  TaliaSetFold_140(a, b) == IF a = {} THEN b ELSE TaliaSetFold_140(a \ {CHOOSE y \in a : TRUE}, b)
  IN TaliaSetFold_140({1, 2}, 0)
inv == fold({x}) = x
next == x' = (fold({x}))'
spec_main == x = 0 /\ [][next]_x
====
"""


class RecursionCheckTests(unittest.TestCase):
    def forms(self, module, cfg="INVARIANT inv\n", extra_cfgs=()):
        with tempfile.TemporaryDirectory() as folder:
            entry = Path(folder) / "port--model"
            entry.mkdir()
            (entry / "Model.tla").write_text(module)
            for index, config in enumerate((cfg, *extra_cfgs)):
                (entry / f"m{index}.cfg").write_text(config)
            return build(folder, {})

    def test_a_form_has_mode_and_context_and_no_fresh_number(self):
        rows = {row["holder"]: row for row in self.forms(MODULE)["forms"]}
        self.assertEqual(rows["fold"]["family"], "TaliaSetFold")
        self.assertEqual(rows["fold"]["origin"], "talia:functions")
        self.assertEqual(rows["fold"]["mode"], "let_operator:per_call")
        self.assertEqual(rows["fold"]["context"], "invariant,prime,step")
        self.assertEqual(rows["hoisted"]["mode"], "let_operator:cached")
        self.assertEqual(rows["hoisted"]["context"], "unreached")

    def test_a_new_form_and_a_moved_form_are_new_keys(self):
        stored = self.forms(MODULE.replace("next == x' = (fold({x}))'", "next == x' = x"))
        new, gone = compare(stored, self.forms(MODULE))
        self.assertEqual([row["holder"] for row in new], ["fold"])
        self.assertEqual(json.loads(json.dumps(gone[0]))["holder"], "fold")
        self.assertEqual(new[0]["context"], "invariant,prime,step")

    def test_a_changed_fresh_number_is_the_same_key(self):
        stored = self.forms(MODULE)
        new, gone = compare(stored, self.forms(MODULE.replace("TaliaSetFold_137", "TaliaSetFold_9")))
        self.assertEqual((new, gone), ([], []))

    def test_a_recursive_form_reached_only_through_the_view(self):
        module = r"""---- MODULE Model ----
EXTENDS Integers
VARIABLE x
RECURSIVE fold(_)
fold(n) == IF n = 0 THEN 0 ELSE 1 + fold(n - 1)
view_value == fold(x)
View == view_value
Next == UNCHANGED x
spec_main == x = 0 /\ [][Next]_x
====
"""
        cfg = "SPECIFICATION spec_main\nVIEW\nView\nCHECK_DEADLOCK FALSE\n"
        rows = self.forms(module, cfg)["forms"]
        self.assertEqual([(row["holder"], row["context"]) for row in rows], [("fold", "view")])

    def test_operator_naming_cfg_sections_are_roots(self):
        module = r"""---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLE x
RECURSIVE fold(_)
fold(n) == IF n = 0 THEN 0 ELSE 1 + fold(n - 1)
Next == UNCHANGED x
====
"""
        cases = [
            ("SYMMETRY", "symmetry", "Permutations({fold(2)})"),
            ("ALIAS", "alias", "[shown |-> fold(x)]"),
            ("POSTCONDITION", "postcondition", "fold(2) = 2"),
            ("INIT", "step", "x = fold(0)"),
            ("NEXT", "step", "x' = fold(x)"),
            ("SPECIFICATION", "step", r"x = fold(0) /\ [][Next]_x"),
            ("CONSTRAINT", "constraint", "fold(x) >= 0"),
            ("ACTION_CONSTRAINT", "action_constraint", "fold(x) = x'"),
            ("INVARIANT", "invariant", "fold(x) >= 0"),
            ("PROPERTY", "property", "[](fold(x) >= 0)"),
        ]
        for section, context, body in cases:
            with self.subTest(section=section):
                source = module.replace("====\n", f"Root == {body}\n====\n", 1)
                cfg = f"{section}\nRoot\nCHECK_DEADLOCK FALSE\n"
                rows = self.forms(source, cfg)["forms"]
                self.assertEqual([(r["holder"], r["context"]) for r in rows], [("fold", context)])

    def test_cfg_overrides_follow_the_paths_of_each_configs_operator(self):
        module = r"""---- MODULE Model ----
EXTENDS Integers
CONSTANT relay(_)
VARIABLE x
RECURSIVE replacement(_), alternate(_), unused(_)
replacement(n) == IF n = 0 THEN 0 ELSE replacement(n - 1)
alternate(n) == IF n = 0 THEN 0 ELSE alternate(n - 1)
unused(n) == IF n = 0 THEN 0 ELSE unused(n - 1)
F(n) == n
View == F(x)
Inv == F(x) >= 0
====
"""
        view = r"""CONSTANTS F <- relay
relay<-replacement
label = "F <- unused"
\* F <- unused
VIEW View
"""
        invariant = "CONSTANT F <-[Model] alternate\nINVARIANT Inv\n"
        rows = self.forms(module, view, (invariant,))["forms"]
        self.assertEqual(
            {row["holder"]: row["context"] for row in rows},
            {"alternate": "invariant,override", "replacement": "override,view", "unused": "unreached"},
        )

    def test_cfg_override_preserves_prime_and_enabled_contexts(self):
        module = r"""---- MODULE Model ----
EXTENDS Integers
CONSTANT F(_)
VARIABLE x
RECURSIVE replacement(_)
replacement(n) == IF n = 0 THEN 0 ELSE replacement(n - 1)
Next == x' = (F(x))'
Spec == x = 0 /\ [][Next]_x /\ WF_x(F(x))
====
"""
        cfg = "CONSTANT F <- replacement\nSPECIFICATION Spec\n"
        rows = self.forms(module, cfg)["forms"]
        self.assertEqual([row["context"] for row in rows], ["enabled,override,prime,step"])


if __name__ == "__main__":
    unittest.main()
