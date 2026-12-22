use super::*;

pub(super) fn collect_type_variables(ty: &ValueType, output: &mut Vec<usize>) {
    ty.any(|node| {
        if let ValueType::Variable(id) = node
            && !output.contains(id)
        {
            output.push(*id);
        }
        false
    });
}
