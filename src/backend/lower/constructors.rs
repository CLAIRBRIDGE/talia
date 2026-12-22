use super::*;

macro_rules! unary { ($($name:ident => $op:ident),* $(,)?) => { $(fn $name(&mut self,value:TlaId)->TlaId{self.node(tla::Kind::Unary(tla::Unary::$op,value))})* }; }
macro_rules! binary { ($($name:ident => $op:ident),* $(,)?) => { $(fn $name(&mut self,a:TlaId,b:TlaId)->TlaId{self.node(tla::Kind::Binary(tla::Binary::$op,a,b))})* }; }

impl generated::Context for Lowering<'_> {
    fn lower(&mut self, id: CoreExprId) -> TlaId {
        self.expression(id)
    }
    fn lower_body(&mut self, id: CoreActionId) -> TlaId {
        self.action(id)
    }
    fn choice_domain(&mut self, id: CoreExprId) -> TlaId {
        self.checked_choice_domain(id)
    }
    fn lower_args(&mut self, id: ArgsId) -> NodesId {
        let values = self.arguments[id.0]
            .clone()
            .into_iter()
            .map(|id| self.expression(id))
            .collect();
        self.list(values)
    }
    fn lower_bodies(&mut self, id: BodiesId) -> NodesId {
        let values = self.bodies[id.0]
            .clone()
            .into_iter()
            .map(|id| self.action(id))
            .collect();
        self.list(values)
    }
    fn lower_arms(&mut self, value: TlaId, id: ArmsId) -> CasesId {
        let mut cases = vec![];
        for (pattern, body) in self.arms[id.0].clone() {
            let tests_value = super::strict_args::pattern_reads_value(&pattern);
            let condition = match pattern {
                source::Pattern::Otherwise => None,
                source::Pattern::Bool(v) => {
                    let literal = self.node(tla::Kind::Literal(tla::Literal::Bool(v)));
                    Some(self.equal(value, literal))
                }
                source::Pattern::Enum { owner, variant } => {
                    let variant = self.text(variant);
                    let literal = self.enum_value(owner, variant);
                    Some(self.equal(value, literal))
                }
                source::Pattern::Record {
                    constructor,
                    bindings,
                    ..
                } => {
                    let (condition, payload) = if !tests_value {
                        (
                            Some(self.node(tla::Kind::Literal(tla::Literal::Bool(true)))),
                            value,
                        )
                    } else if self.apalache {
                        let (condition, payload) =
                            self.apalache_variant_payload(value, &constructor);
                        (Some(condition), payload)
                    } else {
                        let literal = self.node(tla::Kind::Literal(tla::Literal::String(
                            constructor.clone(),
                        )));
                        let actual = self.node(tla::Kind::Field(value, "tag".into()));
                        (Some(self.equal(actual, literal)), value)
                    };
                    let body = self.expression(body);
                    let bindings = bindings
                        .into_iter()
                        .map(|(field, symbol)| {
                            (symbol, self.node(tla::Kind::Field(payload, field)))
                        })
                        .collect::<Vec<_>>();
                    let body = if bindings.is_empty() {
                        body
                    } else {
                        self.node(tla::Kind::Let {
                            bindings,
                            value: body,
                        })
                    };
                    cases.push((condition, body));
                    continue;
                }
                source::Pattern::Tuple { bindings } => {
                    let body = self.expression(body);
                    let bindings = bindings
                        .into_iter()
                        .map(|(path, symbol)| {
                            let mut position = value;
                            for index in path {
                                let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                                    (index + 1).to_string(),
                                )));
                                position = self.node(tla::Kind::Index(position, index));
                            }
                            (symbol, position)
                        })
                        .collect::<Vec<_>>();
                    let body = if bindings.is_empty() {
                        body
                    } else {
                        self.node(tla::Kind::Let {
                            bindings,
                            value: body,
                        })
                    };
                    let condition = self.node(tla::Kind::Literal(tla::Literal::Bool(true)));
                    cases.push((Some(condition), body));
                    continue;
                }
            };
            cases.push((condition, self.expression(body)));
        }
        let id = CasesId(self.cases.len());
        self.cases.push(cases);
        id
    }
    fn case_expression(&mut self, id: CasesId) -> TlaId {
        let cases = self.cases[id.0].clone();
        if cases.len() == 1 && cases[0].0.is_none() {
            return cases[0].1;
        }
        self.node(tla::Kind::Case(cases))
    }
    fn check_type(&mut self, id: TypeId, value: TlaId) -> TlaId {
        self.type_predicate(self.types[id.0].clone(), value)
    }
    fn entry_checks(&mut self, state: SymbolId, fixed: bool, id: EntriesId) -> NodesId {
        self.entry_checks_impl(state, fixed, id)
    }
    fn updated_map(&mut self, state: SymbolId, id: EntriesId) -> TlaId {
        self.updated_map_impl(state, id)
    }
    fn direct_insert(
        &mut self,
        binder: SymbolId,
        source: TlaId,
        key: TlaId,
        value: TlaId,
    ) -> TlaId {
        self.insert_impl(binder, source, key, value)
    }
    fn integer(&mut self, value: TextId) -> TlaId {
        self.node(tla::Kind::Literal(tla::Literal::Int(
            self.texts[value.0].clone(),
        )))
    }
    fn string(&mut self, value: TextId) -> TlaId {
        self.node(tla::Kind::Literal(tla::Literal::String(
            self.texts[value.0].clone(),
        )))
    }
    fn enum_label(&mut self, owner: SymbolId, variant: TextId) -> TextId {
        self.text(format!(
            "{}.{}",
            self.source.symbol(owner).source_name,
            self.texts[variant.0]
        ))
    }
    fn enum_value(&mut self, owner: SymbolId, variant: TextId) -> TlaId {
        let variant = self.texts[variant.0].clone();
        if let Some(symbol) = self
            .symmetric_values
            .get(&(owner, variant.clone()))
            .copied()
        {
            self.node(tla::Kind::Name(symbol))
        } else {
            let variant = self.text(variant);
            let label = self.enum_label(owner, variant);
            self.string(label)
        }
    }
    fn truth(&mut self) -> TlaId {
        self.node(tla::Kind::Literal(tla::Literal::Bool(true)))
    }
    fn falsehood(&mut self) -> TlaId {
        self.node(tla::Kind::Literal(tla::Literal::Bool(false)))
    }
    fn add(&mut self, left: TlaId, right: TlaId) -> TlaId {
        if matches!(
            &self.module.expressions[left.0].kind,
            tla::Kind::Literal(tla::Literal::Int(value)) if value == "0"
        ) {
            return right;
        }
        if matches!(
            &self.module.expressions[right.0].kind,
            tla::Kind::Literal(tla::Literal::Int(value)) if value == "0"
        ) {
            return left;
        }
        self.node(tla::Kind::Binary(tla::Binary::Add, left, right))
    }
    fn zero(&mut self) -> TlaId {
        self.node(tla::Kind::Literal(tla::Literal::Int("0".into())))
    }
    fn name(&mut self, id: SymbolId) -> TlaId {
        self.node(tla::Kind::Name(id))
    }
    fn prime(&mut self, id: SymbolId) -> TlaId {
        self.node(tla::Kind::Prime(id))
    }
    fn call(&mut self, f: TlaId, args: NodesId) -> TlaId {
        self.node(tla::Kind::Call(f, self.nodes[args.0].clone()))
    }
    fn set(&mut self, args: NodesId) -> TlaId {
        self.node(tla::Kind::Set(self.nodes[args.0].clone()))
    }
    fn empty_set(&mut self, source: CoreExprId) -> TlaId {
        let ty = self.source.expression(source).ty.clone();
        self.empty_collection(&ty)
    }
    fn singleton(&mut self, value: TlaId) -> TlaId {
        self.node(tla::Kind::Set(vec![value]))
    }
    fn if_then_else(&mut self, condition: TlaId, yes: TlaId, no: TlaId) -> TlaId {
        self.node(tla::Kind::If { condition, yes, no })
    }
    fn action_guard(&mut self, condition: TlaId, body: TlaId) -> TlaId {
        if self.apalache {
            let value = self.node(tla::Kind::And(vec![condition, body]));
            self.runtime_guards.insert(value.0, (condition, body));
            value
        } else {
            let no = self.falsehood();
            self.node(tla::Kind::If {
                condition,
                yes: body,
                no,
            })
        }
    }
    fn map(&mut self, binder: SymbolId, domain: TlaId, value: TlaId) -> TlaId {
        self.node(tla::Kind::Map {
            binders: vec![(binder, domain)],
            value,
        })
    }
    fn all(&mut self, binder: SymbolId, domain: TlaId, value: TlaId) -> TlaId {
        if bool_literal(self, value) == Some(true) {
            return value;
        }
        self.node(tla::Kind::Quant {
            universal: true,
            binder,
            domain,
            value,
        })
    }
    fn any(&mut self, binder: SymbolId, domain: TlaId, value: TlaId) -> TlaId {
        self.node(tla::Kind::Quant {
            universal: false,
            binder,
            domain,
            value,
        })
    }
    fn assertion(&mut self, condition: TlaId, message: TextId) -> TlaId {
        let f = self.node(tla::Kind::Builtin(tla::Builtin::Assert));
        let message = self.string(message);
        self.node(tla::Kind::Call(f, vec![condition, message]))
    }
    fn mod_message(&mut self) -> TextId {
        self.message("modulo requires a positive divisor")
    }
    fn div_message(&mut self) -> TextId {
        self.message("division requires a positive divisor")
    }
    fn pow_message(&mut self) -> TextId {
        self.message("power requires a non-negative exponent")
    }
    fn pow_zero_message(&mut self) -> TextId {
        self.message("0 ^ 0 is undefined")
    }
    fn pick_message(&mut self) -> TextId {
        self.message("pick has no element to choose (empty set)")
    }
    fn choose(&mut self, binder: SymbolId, domain: TlaId, predicate: TlaId) -> TlaId {
        self.node(tla::Kind::Choose {
            binder,
            domain,
            predicate,
        })
    }
    fn lookup_message(&mut self) -> TextId {
        self.message("map lookup key is absent")
    }
    fn lookup_default(&mut self, source: CoreExprId, key: CoreExprId) -> TlaId {
        let ValueType::Map(_, value) = self.source.expression(source).ty.clone() else {
            unreachable!("checked map lookup source")
        };
        if !value.complete() {
            let source = self.expression(source);
            let key = self.expression(key);
            return self.node(tla::Kind::Index(source, key));
        }
        self.default_value(&value)
    }
    fn domain_message(&mut self) -> TextId {
        self.message("indexed update is outside the fixed domain")
    }
    fn overlap_message(&mut self) -> TextId {
        let message = self.overlap_origin.as_ref().map_or_else(
            || "indexed update targets overlap".into(),
            |first| {
                format!(
                    "indexed update targets overlap; first write at {}:{}:{}",
                    diagnostic_text(&first.file),
                    first.line,
                    first.column
                )
            },
        );
        self.message(&message)
    }
    fn conjoin(&mut self, id: NodesId) -> TlaId {
        self.node(tla::Kind::And(self.nodes[id.0].clone()))
    }
    fn disjoin(&mut self, id: NodesId) -> TlaId {
        self.node(tla::Kind::Or(self.nodes[id.0].clone()))
    }
    fn append(&mut self, id: NodesId, value: TlaId) -> NodesId {
        let mut nodes = self.nodes[id.0].clone();
        nodes.push(value);
        self.list(nodes)
    }
    fn prepend(&mut self, value: TlaId, id: NodesId) -> NodesId {
        let mut nodes = vec![value];
        nodes.extend(self.nodes[id.0].iter().copied());
        self.list(nodes)
    }
    fn stutter(&mut self, action: TlaId, frame: TlaId) -> TlaId {
        self.node(tla::Kind::Stutter { action, frame })
    }
    fn weak_fair(&mut self, frame: TlaId, action: TlaId) -> TlaId {
        self.node(tla::Kind::Fairness {
            strong: false,
            frame,
            action,
        })
    }
    fn strong_fair(&mut self, frame: TlaId, action: TlaId) -> TlaId {
        self.node(tla::Kind::Fairness {
            strong: true,
            frame,
            action,
        })
    }
    fn int_set(&mut self) -> TlaId {
        self.node(tla::Kind::Builtin(tla::Builtin::Int))
    }
    fn bool_set(&mut self) -> TlaId {
        self.node(tla::Kind::Builtin(tla::Builtin::Boolean))
    }
    fn string_set(&mut self) -> TlaId {
        self.node(tla::Kind::Builtin(tla::Builtin::String))
    }
    fn and(&mut self, a: TlaId, b: TlaId) -> TlaId {
        self.node(tla::Kind::And(vec![a, b]))
    }
    fn or(&mut self, a: TlaId, b: TlaId) -> TlaId {
        self.node(tla::Kind::Or(vec![a, b]))
    }
    fn implies(&mut self, a: TlaId, b: TlaId) -> TlaId {
        if bool_literal(self, a) == Some(false)
            || (self.fold_constant_eventually
                && matches!(
                    self.module.expressions[a.0].kind,
                    tla::Kind::Unary(tla::Unary::Eventually, _)
                )
                && self.temporal_constant(a) == Some(false))
        {
            return self.truth();
        }
        self.node(tla::Kind::Binary(tla::Binary::Implies, a, b))
    }
    fn always(&mut self, value: TlaId) -> TlaId {
        if bool_literal(self, value) == Some(true) {
            return value;
        }
        self.node(tla::Kind::Unary(tla::Unary::Always, value))
    }
    fn eventually(&mut self, source: CoreExprId, value: TlaId) -> TlaId {
        if self.fold_constant_eventually {
            if self.temporal_constant(value) == Some(true) {
                return self.truth();
            }
            if self.keep_false_eventually && self.temporal_constant(value) == Some(false) {
                let kept = self.node(tla::Kind::Unary(tla::Unary::Eventually, value));
                self.kept_false_eventually.insert(kept.0);
                return kept;
            }
            if self.source.expression(source).effect.base == source::Level::Constant {
                return value;
            }
        }
        self.node(tla::Kind::Unary(tla::Unary::Eventually, value))
    }
    fn index(&mut self, m: TlaId, k: TlaId) -> TlaId {
        self.node(tla::Kind::Index(m, k))
    }
    fn cardinality(&mut self, value: TlaId) -> TlaId {
        let function = self.node(tla::Kind::Builtin(tla::Builtin::Cardinality));
        self.node(tla::Kind::Call(function, vec![value]))
    }
    fn set_filter(&mut self, binder: SymbolId, domain: TlaId, predicate: TlaId) -> TlaId {
        self.node(tla::Kind::SetFilter {
            binder,
            domain,
            predicate,
        })
    }
    fn set_map(&mut self, binder: SymbolId, domain: TlaId, value: TlaId) -> TlaId {
        self.node(tla::Kind::SetMap {
            binders: vec![(binder, domain)],
            value,
            predicate: None,
        })
    }
    unary! {not=>Not,neg=>Neg,domain=>Domain,unchanged=>Unchanged,power_set=>PowerSet}
    binary! {sub=>Sub,mul=>Mul,divide=>Div,modulo=>Mod,power=>Pow,less=>Less,greater=>Greater,less_equal=>LessEqual,greater_equal=>GreaterEqual,equal=>Equal,not_equal=>NotEqual,range=>Range,contains=>In,union=>Union,intersect=>Intersect,difference=>Difference,subset_eq=>SubsetEq}
}

mod paths;
use paths::bool_literal;
use paths::insert_path;
use paths::path_present;

mod updates;
