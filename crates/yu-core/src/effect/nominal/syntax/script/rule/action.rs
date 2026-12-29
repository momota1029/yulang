//! §9.2–4. Execute one sequence in a single parse handler. The value
//! returned by an item may differ from the input consumed by that item.
use super::*;

type Branch = Sequence<(Option<String>, (Data, Repeat))>;

#[derive(Clone)]
pub(in super::super) struct Action {
    branches: Vec<Branch>,
    whole: bool,
}

impl Action {
    pub(in super::super) fn parsers_mut(&mut self) -> impl Iterator<Item = &mut Data> {
        self.branches
            .iter_mut()
            .flat_map(|b| b.items.iter_mut().map(|(_, (p, _))| p))
    }

    fn single(branch: Branch, whole: bool) -> Data {
        Data::RuleAction(Rc::new(Self {
            branches: vec![branch],
            whole,
        }))
    }
}

impl Driver<'_> {
    fn parse_function(&self, name: &str, site: &Node) -> Check<Data> {
        self.bundled
            .member("std::text::parse", name)
            .cloned()
            .ok_or_else(|| unsupported(site))
    }

    fn parse_helper(
        &mut self,
        env: &Env,
        name: &str,
        args: impl IntoIterator<Item = Data>,
        site: &Node,
    ) -> Check<Data> {
        let helper = self.parse_function(name, site)?;
        args.into_iter()
            .try_fold(helper, |f, arg| self.supply(env, f, arg, site))
    }

    pub(super) fn parser_action(&mut self, env: &Env, parts: Choices, site: &Node) -> Check<Data> {
        let mut branches = Vec::with_capacity(parts.len());
        for sequence in parts {
            branches.push(sequence.lower(|piece, repeat| {
                let parser = match piece {
                    Piece::Group(group) => self.parser_action(env, group, site)?,
                    Piece::Call(key, head, _) => self.lookup(env, &key, &head)?,
                    Piece::Primitive(Atom::Word) => self.parse_function("word", site)?,
                    Piece::Primitive(Atom::Rest) => self.parse_function("rest", site)?,
                    Piece::Primitive(Atom::Token(token)) => {
                        self.parse_helper(env, "token", [Data::literal(Value::Text(token))], site)?
                    }
                    Piece::Primitive(Atom::Rule(p)) => Data::Parser(p),
                };
                Ok((parser, repeat))
            })?);
        }
        Ok(Data::RuleAction(Rc::new(Action {
            branches,
            whole: false,
        })))
    }

    pub(in super::super) fn parse_sequence(
        &mut self,
        env: &Env,
        action: &Action,
        site: &Node,
    ) -> Check<Data> {
        let whole = action.whole;
        let [sequence] = action.branches.as_slice() else {
            let mut alternatives = action
                .branches
                .iter()
                .rev()
                .map(|b| Action::single(b.clone(), whole));
            let mut right = alternatives.next().ok_or_else(|| unsupported(site))?;
            for left in alternatives {
                right = self.parse_helper(env, "rule_choice", [left, right], site)?;
            }
            return self.supply(env, right, Data::unit(), site);
        };
        let mut slots = Vec::with_capacity(sequence.items.len());
        for (i, (name, (parser, repeat))) in sequence.items.iter().enumerate() {
            let p = parser.clone();
            let value = match repeat {
                Repeat::One => self.supply(env, p, Data::unit(), site)?,
                Repeat::Optional => self.parse_helper(env, "rule_trial", [p], site)?,
                Repeat::Many | Repeat::Some => {
                    let required = Data::literal(Value::Bit(*repeat == Repeat::Some));
                    self.parse_helper(env, "rule_gather", [p, required, Data::unit()], site)?
                }
                Repeat::LazyMany | Repeat::LazySome | Repeat::Span => {
                    // A suffix is itself a parser, with the same captured
                    // functions. Only its selected results cross the trial.
                    let start = i + 1;
                    let (suffix, indices) = sequence.suffix(start, whole);
                    let full = Data::literal(Value::Bit(whole));
                    let pair = if *repeat == Repeat::Span {
                        self.parse_helper(env, "rule_span", [suffix, full, Data::unit()], site)?
                    } else {
                        let required = Data::literal(Value::Bit(*repeat == Repeat::LazySome));
                        self.parse_helper(
                            env,
                            "rule_shortest",
                            [p, suffix, required, full, Data::unit()],
                            site,
                        )?
                    };
                    let Data::Tuple(pair) = pair else {
                        return if matches!(pair, Data::Never(_)) {
                            Ok(pair)
                        } else {
                            Err(mismatch(site))
                        };
                    };
                    let [items, rest] = pair.as_ref() else {
                        return Err(mismatch(site));
                    };
                    slots.push((name.clone(), items.clone()));
                    let values = match (indices.len(), rest) {
                        (0, _) => &[][..],
                        (1, _) => std::slice::from_ref(rest),
                        (n, Data::Tuple(xs)) if xs.len() == n => xs.as_ref(),
                        _ => return Err(mismatch(site)),
                    };
                    for (key, _) in &sequence.items[start..] {
                        slots.push((key.clone(), Data::unit()));
                    }
                    for (index, value) in indices.into_iter().zip(values) {
                        slots[start + index].1 = value.clone();
                    }
                    break;
                }
            };
            if matches!(value, Data::Never(_)) {
                return Ok(value);
            }
            slots.push((name.clone(), value));
        }
        Ok(sequence.output.clone().collect(slots).data())
    }

    pub(in super::super) fn match_rule(
        &mut self,
        env: &Env,
        input: usize,
        parser: Data,
        site: &Node,
    ) -> Check<(Data, Vec<(String, Data)>)> {
        let mut sequence = match parser {
            Data::Parser(rule) => return Ok(self.recognize(input, rule)),
            Data::RuleAction(sequence) => sequence,
            _ => return Err(unsupported(site)),
        };
        // In pattern position only the outer named captures are bound.
        let action = Rc::make_mut(&mut sequence);
        action.whole = true;
        for branch in &mut action.branches {
            branch.output = Output::Record;
        }
        let parser = Data::RuleAction(sequence);
        let read = self.parse_function("read_prefix", site)?;
        let partial = self.supply(
            env,
            read,
            Data::Scalar(Base::Str, Expr::Read(input + 1)),
            site,
        )?;
        let result = self.supply(env, partial, parser, site)?;
        // Merge the success record with an empty record on rejection.
        // Only the successful gate will expose the payload to the arm.
        let mut has_success = false;
        let data = match result {
            Data::Variant(slot, origin) => self.dispatch_variant(slot, origin, site, |d, v| {
                d.rule_result(v, site, &mut has_success)
            })?,
            value => self.rule_result(value, site, &mut has_success)?,
        };
        if !has_success {
            return Ok((Data::literal(Value::Bit(false)), Vec::new()));
        }
        let Data::Tuple(pair) = data else {
            return Err(mismatch(site));
        };
        let [test, Data::Record(None, fields)] = pair.as_ref() else {
            return Err(mismatch(site));
        };
        let bindings = fields
            .iter()
            .map(|(name, value)| {
                let value = if let Data::Optional(pair) = value {
                    &pair.1
                } else {
                    value
                };
                (name.clone(), value.clone())
            })
            .collect();
        Ok((test.clone(), bindings))
    }

    fn rule_result(&mut self, data: Data, site: &Node, has_success: &mut bool) -> Check<Data> {
        let Data::Symbol(tag, Some(arg)) = data else {
            return Err(mismatch(site));
        };
        let (test, fields) = match self.tag_name(&tag, site)? {
            ("result", "ok") => {
                let Data::Record(_, found) = arg.as_ref() else {
                    return Err(mismatch(site));
                };
                let payload = found.get("value").ok_or_else(|| mismatch(site))?;
                *has_success |= !matches!(payload, Data::Never(_));
                let rest = found
                    .get("rest")
                    .ok_or_else(|| mismatch(site))?
                    .clone()
                    .require(Base::Str, site)?;
                let test = self.store(
                    Base::Bool,
                    Expr::Binary(Op::TextEq, Box::new(rest), Box::new(product::text(""))),
                );
                (test, payload.clone())
            }
            ("result", "err") => (
                Data::literal(Value::Bit(false)),
                Data::Record(None, Rc::new(Fields::new())),
            ),
            _ => return Err(mismatch(site)),
        };
        Ok(Data::Tuple(vec![test, fields].into()))
    }
}

impl Branch {
    fn suffix(&self, start: usize, whole: bool) -> (Data, Vec<usize>) {
        let items = self.items[start..].to_vec();
        let indices: Vec<_> = (0..items.len())
            .filter(|&i| match &self.output {
                Output::Record => items[i].0.is_some(),
                Output::Tuple(indices) => indices.binary_search(&(i + start)).is_ok(),
                Output::Single(k) => i + start == *k,
                Output::Unit => false,
            })
            .collect();
        let output = match indices.as_slice() {
            [] => Output::Unit,
            &[i] => Output::Single(i),
            _ => Output::Tuple(indices.clone()),
        };
        (Action::single(Sequence { items, output }, whole), indices)
    }
}
