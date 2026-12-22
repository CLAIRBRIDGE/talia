use super::{
    graph::*,
    level_calls::Operand,
    levels::{LevelPass, LevelRule},
    signatures::*,
};

impl LevelPass<'_> {
    pub(super) fn shapes(
        &mut self,
        id: ExprId,
        name: &str,
        args: &[Operand],
        ranges: &[Operand],
        out: &mut LevelSummary,
    ) {
        let e = self.scope.expressions[id.0].clone();
        let mut message = None;
        if matches!(name, "[]" | "<>")
            && args
                .first()
                .is_some_and(|a| a.summary.level == Level::Action)
            && let Some(child) = e.children.first()
        {
            let arg = &self.scope.expressions[child.0];
            let expected = if name == "[]" {
                "$SquareAct"
            } else {
                "$AngleAct"
            };
            if matches!(
                arg.occurrence,
                Some(OccurrenceBinding::Bound(_) | OccurrenceBinding::SelectorView { .. })
            ) && !matches!(arg.occurrence, Some(OccurrenceBinding::Bound(ResolvedCallee::Language(l))) if super::language::name(l) == expected)
            {
                message = Some(
                    if name == "[]" {
                        "[] followed by action not of form [A]_v."
                    } else {
                        "<> followed by action not of form <<A>>_v."
                    }
                    .to_string(),
                );
            }
        }
        if matches!(name, "~>" | "-+->") && args.iter().any(|a| a.summary.level == Level::Action) {
            message =
                Some("Action used where only temporal formula or state predicate allowed.".into());
        }
        if matches!(
            name,
            "\\land" | "\\lor" | "=>" | "\\equiv" | "$ConjList" | "$DisjList"
        ) && args.iter().any(|a| a.summary.level == Level::Action)
            && args.iter().any(|a| a.summary.level == Level::Temporal)
        {
            let name = match name {
                "$ConjList" => "Conjunction list",
                "$DisjList" => "Disjunction list",
                other => other,
            };
            message = Some(format!(
                "{name} has both temporal formula and action as arguments."
            ));
        }
        if let Some(message) = message {
            self.diagnostic(LevelRule::L12, message, &e.span);
        }
        if matches!(name, "$BoundedExists" | "$BoundedForall") && out.level == Level::Temporal {
            for (index, range) in ranges.iter().enumerate() {
                if range.summary.level == Level::Action {
                    self.diagnostic(
                        LevelRule::L12,
                        "Action-level bound of quantified temporal formula.".into(),
                        &self.scope.expressions[e.children[index].0].span,
                    );
                }
            }
        }
    }
}
