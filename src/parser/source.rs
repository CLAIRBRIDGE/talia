use super::Rule;
use crate::ast::{Diagnostic, Span};
use pest::error::ErrorVariant;

const MAX_EXPECTED: usize = 5;

pub struct Source<'a> {
    file: &'a str,
    text: &'a str,
    line_starts: Vec<usize>,
    utf16: Vec<usize>,
    bytes: Vec<usize>,
}

impl<'a> Source<'a> {
    pub fn new(file: &'a str, text: &'a str) -> Self {
        let mut line_starts = vec![0];
        let mut utf16 = vec![0; text.len() + 1];
        let mut units = 0;
        for (byte, character) in text.char_indices() {
            utf16[byte] = units;
            units += character.len_utf16();
            utf16[byte + character.len_utf8()] = units;
            if character == '\n' {
                line_starts.push(byte + 1);
            }
        }
        let mut bytes = vec![text.len(); units + 1];
        for (byte, _) in text.char_indices() {
            bytes[utf16[byte]] = byte;
        }
        Self {
            file,
            text,
            line_starts,
            utf16,
            bytes,
        }
    }

    pub fn span(&self, span: pest::Span<'_>) -> Span {
        self.range(span.start(), span.end())
    }

    pub fn range(&self, start: usize, end: usize) -> Span {
        let line = self
            .line_starts
            .partition_point(|position| *position <= start)
            - 1;
        Span {
            file: self.file.into(),
            line: line + 1,
            column: self.utf16[start] - self.utf16[self.line_starts[line]] + 1,
            start: self.utf16[start],
            end: self.utf16[end],
            node: None,
        }
    }

    pub fn through(&self, first: &Span, end: usize) -> Span {
        Span {
            end: self.utf16[end],
            ..first.clone()
        }
    }

    pub fn first_token(&self, span: pest::Span<'_>) -> Span {
        let text = span.as_str();
        let length = if text
            .starts_with(|character: char| character.is_ascii_alphanumeric() || character == '_')
        {
            text.bytes()
                .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
                .count()
        } else {
            text.chars().next().map_or(0, char::len_utf8)
        };
        self.range(span.start(), span.start() + length)
    }

    pub fn text(&self, span: &Span) -> &'a str {
        &self.text[self.byte_offset(span.start)..self.byte_offset(span.end)]
    }

    pub fn byte_offset(&self, units: usize) -> usize {
        self.bytes.get(units).copied().unwrap_or(self.text.len())
    }

    pub fn diagnostic(&self, error: pest::error::Error<Rule>) -> Diagnostic {
        let start = match error.location {
            pest::error::InputLocation::Pos(position) => position,
            pest::error::InputLocation::Span((start, _)) => start,
        };
        let end = start + self.text[start..].chars().next().map_or(0, char::len_utf8);
        let message = match error.variant {
            ErrorVariant::ParsingError { positives, .. } => {
                self.parse_error_message(start, &positives)
            }
            ErrorVariant::CustomError { message } => message,
        };
        self.range(start, end).error(message)
    }

    fn parse_error_message(&self, start: usize, positives: &[Rule]) -> String {
        let found = found_token(&self.text[start..]);
        let mut expected = if start == self.text.len() {
            unclosed_delimiter(self.text)
                .into_iter()
                .map(str::to_owned)
                .collect()
        } else {
            Vec::new()
        };

        if expected.is_empty() {
            let expression_or_choose = positives.contains(&Rule::kw_choose);
            for rule in positives {
                let descriptions = if expression_or_choose && *rule == Rule::name {
                    &["an expression"][..]
                } else {
                    expected_rule(*rule)
                };
                for description in descriptions {
                    if !expected.iter().any(|item| item == description) {
                        expected.push((*description).to_owned());
                    }
                }
            }
        }

        if expected.is_empty() {
            format!("unexpected {found}")
        } else {
            let truncated = expected.len() > MAX_EXPECTED;
            expected.truncate(MAX_EXPECTED);
            if truncated {
                expected.push("...".into());
            }
            format!(
                "unexpected {found}, expected {}",
                join_alternatives(&expected)
            )
        }
    }
}

fn found_token(input: &str) -> String {
    let Some(first) = input.chars().next() else {
        return "end of input".into();
    };
    if first == '\n' {
        return "a line break".into();
    }
    if first == '\r' {
        return "a line break".into();
    }
    if first.is_ascii_alphanumeric() || first == '_' {
        let length = input
            .bytes()
            .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
            .count();
        return format!("`{}`", &input[..length]);
    }
    let token = [
        "<=>", "-->", "|->", "=>", "==", "!=", "<=", ">=", "&&", "||", "..", "->",
    ]
    .into_iter()
    .find(|token| input.starts_with(token))
    .map_or_else(|| first.to_string(), str::to_owned);
    format!("`{token}`")
}

fn unclosed_delimiter(input: &str) -> Option<&'static str> {
    let mut stack = Vec::new();
    let characters = input.chars().peekable();
    let mut string = false;
    let mut escaped = false;
    let mut comment = false;
    for character in characters {
        if comment {
            if character == '\n' {
                comment = false;
            }
        } else if string {
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == '"' {
                string = false;
            }
        } else if character == '"' {
            string = true;
        } else if character == '#' {
            comment = true;
        } else if matches!(character, '(' | '[' | '{') {
            stack.push(character);
        } else if matches!(character, ')' | ']' | '}') {
            let opening = match character {
                ')' => '(',
                ']' => '[',
                '}' => '{',
                _ => unreachable!(),
            };
            if stack.last() == Some(&opening) {
                stack.pop();
            }
        }
    }
    match stack.last() {
        Some('(') => Some("`)`"),
        Some('[') => Some("`]`"),
        Some('{') => Some("`}`"),
        _ => None,
    }
}

fn join_alternatives(alternatives: &[String]) -> String {
    match alternatives {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} or {second}"),
        _ => {
            let (last, rest) = alternatives
                .split_last()
                .expect("at least three alternatives");
            format!("{}, or {last}", rest.join(", "))
        }
    }
}

fn expected_rule(rule: Rule) -> &'static [&'static str] {
    use Rule::*;
    match rule {
        EOI
        | WHITESPACE
        | COMMENT
        | lines
        | line_break
        | next_item
        | comma
        | suffix
        | record_item
        | primary
        | word_rest
        | escape
        | module_item
        | path_segment
        | annotated_declaration
        | declaration
        | init_statement
        | spec_clause
        | statement
        | direct_write_start
        | pattern_item
        | arm_body
        | pipe_body
        | pick_operand
        | enabled_operand
        | derived_statement
        | kw_derived
        | process_declaration
        | kw_process => &[],

        expression_input
        | expression
        | equivalence
        | implication
        | disjunction
        | conjunction
        | comparison
        | coalesce
        | range
        | sum
        | product
        | prefix
        | power
        | postfix
        | unary
        | pick_expression
        | enabled_expression
        | reference
        | indexed_primed_reference
        | lambda
        | if_expression
        | case_expression
        | temporal_expression
        | braced_collection
        | bracketed_collection
        | map_comprehension
        | set_filter
        | set_image
        | list_filter
        | list_image
        | map_literal
        | set_literal
        | choose_expression
        | unreachable_expression
        | list_literal
        | finite_quantifier
        | value_quantifier => &["an expression"],
        program => &["a declaration"],
        use_declaration | kw_use => &["`use`"],
        use_path => &["a root-relative module path"],
        use_selection => &["`*`", "`{`"],
        star => &["`*`"],
        instance_declaration | kw_inst => &["`inst`"],
        instance_index => &["`["],
        instance_argument => &["an instance parameter"],
        instance_mapping => &["`maps`"],
        instance_mapping_entry => &["a mapped state"],
        next_input | next_statement => &["`next`"],
        block_updates | init_block | action_block | next_write_block | expression_block
        | spec_clause_block => &["`{`"],
        fragment_application => &["an update fragment"],
        update | init_update | direct_write => &["a state update"],
        target => &["a state name"],
        target_name => &["an expression"],
        prime => &["`'`"],
        arguments | record_arguments | tuple_literal | parenthesized | parameters
        | type_arguments | tuple_type | tuple_pattern => &["`(`"],
        copy_argument | pattern_rest | map_spread => &["`..`"],
        record_field | pattern_field => &["a named field"],
        record_pun => &["a field name"],
        slice_both | slice_from | slice_to | slice_all | index_suffix | state_domain => &["`[`"],
        member_suffix | position_suffix => &["`.`"],
        equivalence_operator => &["`<=>`"],
        implies_operator => &["`=>`"],
        or_operator => &["`||`"],
        and_operator => &["`&&`"],
        comparison_operator => &[
            "`==`",
            "`!=`",
            "`<`",
            "`>`",
            "`<=`",
            "`>=`",
            "`in`",
            "`notin`",
            "`subseteq`",
        ],
        coalesce_operator => &["`??`"],
        range_operator => &["`..`"],
        additive_operator => &["`+`", "`-`", "`union`"],
        multiplicative_operator => &["`*`", "`//`", "`%`", "`intersect`"],
        power_operator => &["`^`"],
        unary_operator => &["`!`", "`-`"],
        boolean => &["`True`", "`False`"],
        name | word | pattern_binding | qualified_name | qualified_reference | type_name => {
            &["a name"]
        }
        unsupported_primary => &["an expression"],
        keyword => &["a keyword"],
        number => &["a number"],
        string => &["a string"],
        outcome => &["an expected outcome"],
        type_constructor => &["a type constructor"],
        init_choose | choose_statement => &["`choose`"],
        init_call => &["`(`"],
        init_argument => &["a state argument"],
        init_assign => &["`|->`", "`=`"],
        init_argument_assign => &["`|->`", "`:`"],
        function_requires => &["`requires`"],
        function_decreases => &["`decreases`"],
        fairness_clause => &["`fair`"],
        constraint_clause => &["`constraint`"],
        view_clause => &["`view`"],
        action_constraint_clause => &["`action constraint`"],
        check_clause => &["`check`"],
        refinement_clause => &["`refines`"],
        symmetric_clause => &["`symmetric`"],
        fairness_target => &["an action name"],
        fairness_frame => &["`on`"],
        spec_allowance => &["`allow`"],
        spec_expectation => &["`expect`"],
        run_clause => &["`run`"],
        input => &["a state name"],
        annotation | value_annotation => &["`:`"],
        function_type | range_type | type_syntax => &["a type"],
        return_type => &["`->`"],
        parameter => &["a parameter"],
        require_statement => &["`require`"],
        assert_statement | kw_assert => &["`assert`"],
        let_statement => &["`let`"],
        inline_action => &["`action`"],
        when_statement => &["`when`"],
        next_if => &["`if`"],
        binder_list | binder_group | binder_pattern => &["a binder"],
        invocation => &["an action call"],
        statement_keyword => &["a statement"],
        case_arm => &["a case arm"],
        pattern => &["a pattern"],
        constructor_pattern => &["a constructor pattern"],
        map_entry => &["a map entry"],
        property_keyword => &["`invariant`", "`temporal`", "`reach`"],
        temporal_keyword => &["`always`", "`eventually`"],
        quantifier_keyword => &["`all`", "`any`"],
        enum_declaration | kw_type => &["`type`"],
        parameter_declaration | kw_param => &["`param`"],
        constant_declaration | kw_const => &["`const`"],
        derived_declaration => &["`derived`"],
        state_declaration | kw_state => &["`state`"],
        init_declaration | kw_init => &["`init`"],
        function_declaration | kw_fn => &["`fn`"],
        action_declaration | kw_action => &["`action`"],
        update_declaration | kw_update => &["`update`"],
        step_declaration | kw_step => &["`step`"],
        assume_declaration | kw_assume => &["`assume`"],
        property_declaration => &["a property declaration"],
        spec_declaration | kw_spec => &["`spec`"],
        scenario_declaration | kw_scenario => &["`scenario`"],
        kw_expect => &["`expect`"],
        kw_allow => &["`allow`"],
        kw_fair => &["`fair`"],
        kw_strong => &["`strong`"],
        kw_on => &["`on`"],
        kw_run => &["`run`"],
        kw_symmetric => &["`symmetric`"],
        kw_constraint => &["`constraint`"],
        kw_view => &["`view`"],
        kw_check => &["`check`"],
        kw_maps => &["`maps`"],
        kw_refines => &["`refines`"],
        kw_in => &["`in`"],
        kw_for => &["`for`"],
        kw_requires => &["`requires`"],
        kw_decreases => &["`decreases`"],
        kw_unreachable => &["`unreachable`"],
        kw_env => &["`env`"],
        kw_require => &["`require`"],
        kw_next => &["`next`"],
        kw_let => &["`let`"],
        kw_choose => &["`choose`"],
        kw_pick => &["`pick`"],
        kw_enabled => &["`enabled`"],
        kw_if => &["`if`"],
        kw_when => &["`when`"],
        kw_else => &["`else`"],
        kw_case => &["`case`"],
        kw_as => &["`as`"],
        kw_pub => &["`pub`"],
        type_parameters => &["type parameters"],
        kw_tracks => &["`tracks`"],
        process_start | kw_start => &["`start`"],
        process_stage | stage_source | stage_targets => &["a stage"],
        stage_header => &["`:`"],
        stage_except | stage_any => &["`_`"],
        stage_set => &["`{`"],
        question_mark => &["`?`"],
    }
}
