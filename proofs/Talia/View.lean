import Talia.View.Model
import Talia.View.Soundness
import Talia.View.Examples
import Talia.View.StepChecks
import Talia.View.Layout
import Talia.View.Route

/-! View safety on the core: the model (`View/Model.lean`), the rule
R1 to R8 and its soundness (`View/Soundness.lean`), one model per condition
(`View/Examples.lean`), the step checks and action tests (`View/StepChecks.lean`), the order of a layered
layout (`View/Layout.lean`), and the properties of its routes (`View/Route.lean`). `scripts/lean/check_lean_view.py` checks these files with their false variants. -/
