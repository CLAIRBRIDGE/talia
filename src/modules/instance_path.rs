use super::*;

#[derive(Clone)]
pub(super) struct InstancePath {
    pub(super) instance: String,
    pub(super) members: Vec<String>,
    pub(super) indices: Vec<(usize, Expr)>,
}

impl InstancePath {
    pub(super) fn member(&self) -> String {
        self.members.join(".")
    }
}

pub(super) fn instance_path(expression: &Expr) -> Option<InstancePath> {
    fn collect(
        expression: &Expr,
        members: &mut Vec<String>,
        indices: &mut Vec<(usize, Expr)>,
    ) -> Option<String> {
        match &expression.kind {
            ExprKind::Name(name) => Some(name.clone()),
            ExprKind::Parenthesized(value) => collect(value, members, indices),
            ExprKind::Member(value, member) => {
                let instance = collect(value, members, indices)?;
                members.push(member.clone());
                Some(instance)
            }
            ExprKind::Index(value, index) => {
                let instance = collect(value, members, indices)?;
                indices.push((members.len(), index.as_ref().clone()));
                Some(instance)
            }
            _ => None,
        }
    }

    let mut members = Vec::new();
    let mut indices = Vec::new();
    let instance = collect(expression, &mut members, &mut indices)?;
    Some(InstancePath {
        instance,
        members,
        indices,
    })
}
