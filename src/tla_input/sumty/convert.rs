use super::super::ast::{Expr, Kind};
use super::decl::{Mapping, SumDecl};
use super::expect::{Conv, Mode, Pass};
use super::graph::Need;
use super::resolve::Member;
use super::ty::{Head, Nil, STy, describe};

impl<'p, 'a, 'm> Pass<'p, 'a, 'm> {
    pub fn conv(
        &mut self,
        found: &STy,
        expected: &STy,
        mode: Mode,
        e: Option<&Expr>,
        depth: usize,
    ) -> Result<Conv, String> {
        if found == expected || matches!(found, STy::Unknown) || matches!(expected, STy::Unknown) {
            return Ok(Conv::Same);
        }
        if depth > 16 {
            return Err("a type too deep for the conversions".into());
        }
        let tables = self.r.tables;
        let next = |me: &mut Self, f: &STy, x: &STy| me.conv(f, x, mode, None, depth + 1);
        match (expected, found) {
            (STy::Enum(_) | STy::Lone(_), STy::Enum(_) | STy::Lone(_)) => {
                let (to, from) = (member(expected), member(found));
                self.r.aliases.insert((from, to));
                Ok(Conv::Same)
            }
            (STy::Sum(s), _) if !self.r.ctors_for(*s, found).is_empty() => {
                let ctors = self.r.ctors_for(*s, found);
                let decl = &tables.sums[*s];
                let ctor = match (&decl.mapping, ctors.as_slice()) {
                    (Mapping::Tag(Some(field)), _) => proven_ctor(decl, field, &ctors, e)?,
                    (_, [one]) => *one,
                    _ => return Err(format!("two constructors of {} can hold this value (A08)", decl.name)),
                };
                let payload = decl.value_ty(ctor);
                let inner = self.conv(found, &payload, mode, e, depth + 1)?;
                Ok(Conv::Ctor { sum: *s, ctor, inner: Box::new(inner) })
            }
            (STy::Opt(_, nil), STy::Atom(_) | STy::Lone(_)) if found.head() == Some(Head::from_nil(*nil)) => Ok(Conv::NoneValue),
            (STy::Opt(payload, _), _) if !matches!(found, STy::Opt(..)) && self.r.accepts(payload, found, 0) => {
                Ok(Conv::Some(Box::new(self.conv(found, payload, mode, e, depth + 1)?)))
            }
            _ if found.head() == expected.head() => {
                let element = match (expected, e) {
                    (STy::Set(_), Some(set)) if matches!(set.kind, Kind::RecordSet(_)) => Some(set),
                    _ => None,
                };
                let parts: Vec<Conv> = found
                    .comps()
                    .iter()
                    .zip(expected.comps())
                    .map(|(f, x)| self.conv(f, &x, mode, element, depth + 1))
                    .collect::<Result<_, _>>()?;
                if parts.iter().all(|part| *part == Conv::Same) {
                    return Ok(Conv::Same);
                }
                Ok(match expected {
                    STy::Set(_) => Conv::Image(Box::new(parts[0].clone())),
                    STy::Seq(_) => Conv::List(Box::new(parts[0].clone())),
                    STy::Map(..) if parts[0] != Conv::Same => {
                        return Err("a function whose keys need a conversion (not supported yet)".into());
                    }
                    STy::Map(..) => Conv::Values(Box::new(parts[1].clone())),
                    STy::Tuple(_) => Conv::Tuple(parts),
                    STy::Record(fields) => Conv::Record(fields.keys().cloned().zip(parts).collect()),
                    _ => return Err(format!("{found:?} as {expected:?}")),
                })
            }
            (_, STy::Sum(s)) if mode != Mode::Widen => {
                let decl = &tables.sums[*s];
                let ctor = (0..decl.ctors.len()).find(|c| self.r.accepts(expected, &decl.value_ty(*c), 0));
                let Some(ctor) = ctor else {
                    return Err(format!("a key of type {expected:?} read from the declared type {}", decl.name));
                };
                let inner = next(self, &decl.value_ty(ctor), expected)?;
                let narrow = Conv::Narrow { sum: *s, ctor, inner: Box::new(inner) };
                Ok(if mode == Mode::Skip { Conv::Skip(Box::new(narrow)) } else { narrow })
            }
            (_, STy::Opt(payload, _)) if mode != Mode::Widen => {
                let inner = next(self, payload, expected)?;
                Ok(Conv::Unwrap(Box::new(inner)))
            }
            (_, STy::Sum(_) | STy::Opt(..)) => Err(
                "a value of a declared sum or Option meets a slot of one of its kinds: the import does not narrow a value there (it narrows only at a function key and where an operator reads the kind, the places where TLC checks the kind)".into(),
            ),
            _ => Err(format!(
                "one value has two kinds: {} and {} (typing class T2)",
                describe(&found.head().expect("known"), tables),
                describe(&expected.head().expect("known"), tables)
            )),
        }
    }

    pub(super) fn read_convs(&mut self) {
        let reads = self.rel.g.reads.clone();
        for read in reads {
            let ty = self.r.ty(read.cls);
            match self.read_conv(&ty, &read.need, 0) {
                Ok(Some(conv)) => {
                    if let Some(position) = self.rel.lazy_reads.get(&read.node)
                        && !self.rel.dominated.contains(&read.node)
                    {
                        self.refusals.push((
                            read.at.clone(),
                            format!(
                                "a value of a declared sum or Option read as a set at {position}, where TLC evaluates the set lazily and may not stop"
                            ),
                        ));
                        continue;
                    }
                    self.reads.insert(read.node, conv);
                }
                Ok(None) => {}
                Err(text) => self.refusals.push((read.at.clone(), text)),
            }
        }
    }

    fn read_conv(&mut self, ty: &STy, need: &Need, depth: usize) -> Result<Option<Conv>, String> {
        if depth > 8 {
            return Err("a read too deep".into());
        }
        let tables = self.r.tables;
        match (ty, need) {
            (STy::Unknown, _) => Ok(None),
            (_, Need::Head(head)) if ty.head().as_ref() == Some(head) => Ok(None),
            (STy::Record(fields), Need::Field(field)) if fields.contains_key(field) => Ok(None),
            (STy::Seq(_) | STy::Tuple(_) | STy::Record(_), Need::Head(Head::Map)) => Ok(None),
            (STy::Opt(payload, _), _) => {
                let inner = self
                    .read_conv(payload, need, depth + 1)?
                    .unwrap_or(Conv::Same);
                Ok(Some(Conv::Unwrap(Box::new(inner))))
            }
            (STy::Sum(s), _) => {
                let decl = &tables.sums[*s];
                match need {
                    Need::Field(field) if matches!(decl.mapping, Mapping::Tag(_)) => {
                        let holders = (0..decl.ctors.len())
                            .filter(|c| matches!(decl.value_ty(*c), STy::Record(ref f) if f.contains_key(field)))
                            .count();
                        if holders == 0 {
                            return Err(format!(
                                "the field {field} of the declared type {}, which no constructor has",
                                decl.name
                            ));
                        }
                        Ok(Some(Conv::Field {
                            sum: *s,
                            field: field.clone(),
                            missing: holders < decl.ctors.len(),
                        }))
                    }
                    _ => {
                        let mut found = Vec::new();
                        for ctor in 0..decl.ctors.len() {
                            let value = decl.value_ty(ctor);
                            if let Ok(inner) = self.read_conv(&value, need, depth + 1) {
                                found.push((ctor, inner.unwrap_or(Conv::Same)));
                            }
                        }
                        match found.as_slice() {
                            [(ctor, inner)] => Ok(Some(Conv::Narrow {
                                sum: *s,
                                ctor: *ctor,
                                inner: Box::new(inner.clone()),
                            })),
                            [] => Err(format!(
                                "a value of the declared type {} read as {need:?}",
                                decl.name
                            )),
                            _ => Err(format!(
                                "a read of the declared type {} that two constructors answer",
                                decl.name
                            )),
                        }
                    }
                }
            }
            _ => Err(format!("a value of type {ty:?} read as {need:?}")),
        }
    }
}

impl Head {
    fn from_nil(nil: Nil) -> Head {
        match nil {
            Nil::Atom(a) => Head::Atom(a),
            Nil::Lone(l) => Head::Lone(l),
        }
    }
}

fn member(ty: &STy) -> Member {
    match ty {
        STy::Enum(e) => Member::Enum(*e),
        STy::Lone(l) => Member::Lone(*l),
        _ => unreachable!("a model value"),
    }
}

fn proven_ctor(
    decl: &SumDecl,
    field: &str,
    ctors: &[usize],
    e: Option<&Expr>,
) -> Result<usize, String> {
    let name = &decl.name;
    let tags = e.and_then(|e| tag_values(e, field));
    let tag = match tags.as_deref() {
        Some([tag]) => tag,
        Some(tags) => {
            return Err(format!(
                "a record set whose field {field} holds several tags ({}) meets the declared type {name} (declared at {}): the import does not split a record set by tag",
                tags.iter()
                    .map(|t| format!("\"{t}\""))
                    .collect::<Vec<_>>()
                    .join(", "),
                decl.at
            ));
        }
        None => {
            return Err(format!(
                "the tag of this record is not proven: it meets the declared type {name} by tag {field} (declared at {}), and the import writes such a record only from a record literal whose field {field} is a string, or from a record set whose field {field} is a set of one string",
                decl.at
            ));
        }
    };
    let Some(ctor) = decl
        .ctors
        .iter()
        .position(|c| c.tag.as_deref() == Some(tag.as_str()))
    else {
        return Err(format!(
            "the tag \"{tag}\" in the field {field} is not a tag of the declared type {name} (declared at {})",
            decl.at
        ));
    };
    if !ctors.contains(&ctor) {
        return Err(format!(
            "this record has the tag \"{tag}\" of {} in the field {field}, but not the fields of {} (the declared type {name}, declared at {}): TLC keeps the record as written",
            decl.ctors[ctor].name, decl.ctors[ctor].name, decl.at
        ));
    }
    Ok(ctor)
}

fn tag_values(e: &Expr, field: &str) -> Option<Vec<String>> {
    let fields = match &e.kind {
        Kind::Record(fields) | Kind::RecordSet(fields) => fields,
        _ => return None,
    };
    let value = &fields.iter().find(|(name, _)| name == field)?.1;
    match (&e.kind, &value.kind) {
        (Kind::Record(_), Kind::Str(text)) => Some(vec![text.clone()]),
        (Kind::RecordSet(_), Kind::SetEnum(items)) => items
            .iter()
            .map(|item| match &item.kind {
                Kind::Str(text) => Some(text.clone()),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}
