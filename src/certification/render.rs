use super::ir::{Clause, Formula, Packet, Scalar, Term};
use pretty::RcDoc;

type Doc = RcDoc<'static, ()>;

fn parens(doc: Doc) -> Doc {
    RcDoc::text("(").append(doc).append(")")
}

fn scalar(value: &Scalar) -> Doc {
    RcDoc::text(match value {
        Scalar::Boolean(value) => {
            if *value {
                "TRUE".into()
            } else {
                "FALSE".into()
            }
        }
        Scalar::Integer(value) => value.to_string(),
    })
}

fn variable(key: usize, packet: &Packet) -> Result<Doc, String> {
    let name = packet
        .state_names
        .get(key)
        .ok_or("IR references an undeclared state")?;
    Ok(RcDoc::text(format!("v_{name}")))
}

fn term(value: &Term, packet: &Packet) -> Result<Doc, String> {
    match value {
        Term::Literal(value) => Ok(scalar(value)),
        Term::Before(key) => variable(*key, packet),
        Term::After(key) => Ok(variable(*key, packet)?.append("'")),
    }
}

fn formula(value: &Formula, packet: &Packet) -> Result<Doc, String> {
    Ok(match value {
        Formula::Truth => RcDoc::text("TRUE"),
        Formula::Atom(Clause::Equal(left, right)) => parens(
            term(left, packet)?
                .append(" = ")
                .append(term(right, packet)?),
        ),
        Formula::Atom(Clause::Unchanged(key)) => {
            parens(RcDoc::text("UNCHANGED ").append(variable(*key, packet)?))
        }
        Formula::Both(left, right) => parens(
            formula(left, packet)?
                .append(RcDoc::line())
                .append("/\\ ")
                .append(formula(right, packet)?),
        )
        .nest(2)
        .group(),
    })
}

fn identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|character| character.is_ascii_alphabetic() || character == '_')
        && chars.all(|character| character.is_ascii_alphanumeric() || character == '_')
}

fn render_doc(document: Doc, width: usize) -> Result<String, String> {
    let mut bytes = vec![];
    document
        .render(width, &mut bytes)
        .map_err(|error| error.to_string())?;
    String::from_utf8(bytes).map_err(|error| error.to_string())
}

pub fn render_main(packet: &Packet, module: &str, spec: &str) -> Result<String, String> {
    if packet.format != 1
        || packet.state_names.is_empty()
        || packet.initial.len() != packet.state_names.len()
        || packet.state_names.iter().any(|name| !identifier(name))
        || !identifier(module)
        || !identifier(spec)
    {
        return Err("invalid scalar IR module shape".into());
    }
    let names = packet
        .state_names
        .iter()
        .map(|name| format!("v_{name}"))
        .collect::<Vec<_>>();
    let types = packet
        .initial
        .iter()
        .map(|value| match value {
            Scalar::Boolean(_) => "Bool",
            Scalar::Integer(_) => "Int",
        })
        .collect::<Vec<_>>();
    let variables = names
        .iter()
        .zip(&types)
        .enumerate()
        .map(|(index, (name, kind))| {
            format!(
                "\\* @type: {kind};\n{name}{}",
                if index + 1 == names.len() { "" } else { "," }
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let initial = names
        .iter()
        .cloned()
        .map(RcDoc::text)
        .zip(&packet.initial)
        .map(|(name, value)| parens(name.append(" = ").append(scalar(value))));
    let initial = render_doc(
        parens(RcDoc::intersperse(initial, RcDoc::line().append("/\\ ")))
            .nest(2)
            .group(),
        100,
    )?;
    let next = render_doc(formula(&packet.output, packet)?, 100)?;
    let type_ok = names
        .iter()
        .zip(&types)
        .map(|(name, kind)| {
            format!(
                "({name} \\in {})",
                if *kind == "Bool" { "BOOLEAN" } else { "Int" }
            )
        })
        .collect::<Vec<_>>()
        .join(" /\\ ");
    Ok(format!(
        concat!(
            "---------------- MODULE {module} ----------------\n",
            "EXTENDS Integers, TLC\n\n",
            "VARIABLES\n{variables}\n",
            "\\* @type: <<{type_tuple}>>;\n",
            "vars == <<{names}>>\n\n",
            "\\* @type: Bool;\nInit == {initial}\n\n",
            "\\* @type: Bool;\nNext == {next}\n\n",
            "\\* @type: Bool;\n{spec} == ((Init /\\ ([][Next]_vars)))\n\n",
            "\\* @type: Bool;\nTaliaTypeOK == ({type_ok})\n\n",
            "=================================================\n"
        ),
        module = module,
        variables = variables,
        type_tuple = types.join(", "),
        names = names.join(", "),
        initial = initial,
        next = next,
        spec = spec,
        type_ok = type_ok,
    ))
}

pub fn render(packet: &Packet, width: usize) -> Result<String, String> {
    if packet.format != 1
        || packet.state_names.is_empty()
        || packet.initial.len() != packet.state_names.len()
        || packet.state_names.iter().any(|name| !identifier(name))
    {
        return Err("invalid scalar IR module shape".into());
    }
    let variables = (0..packet.state_names.len())
        .map(|key| variable(key, packet))
        .collect::<Result<Vec<_>, _>>()?;
    let names = RcDoc::intersperse(variables.clone(), RcDoc::text(", "));
    let initial = variables
        .into_iter()
        .zip(&packet.initial)
        .map(|(name, value)| parens(name.append(" = ").append(scalar(value))));
    let init = parens(RcDoc::intersperse(initial, RcDoc::line().append("/\\ ")))
        .nest(2)
        .group();
    let lines = vec![
        RcDoc::text("---- MODULE Model ----"),
        RcDoc::text("EXTENDS Integers"),
        RcDoc::text("VARIABLES ").append(names.clone()),
        RcDoc::text("Init == ").append(init),
        RcDoc::text("Next == ").append(formula(&packet.output, packet)?),
        RcDoc::text("Spec == Init /\\ [][Next]_<<")
            .append(names)
            .append(">>"),
        RcDoc::text("===="),
    ];
    render_doc(RcDoc::intersperse(lines, RcDoc::hardline()), width)
}
