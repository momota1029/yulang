//! §9.2–4. Execute one sequence in a single parse handler. The value
//! returned by an item may differ from the input consumed by that item.
use super::*;

impl Driver<'_> {
    fn parse_function(&self, name: &str, site: &Node) -> Check<Data> {
        self.bundled
            .qualified("std::text::parse", name)
            .cloned()
            .ok_or_else(|| unsupported(site))
    }

    pub(super) fn parser_action(
        &mut self,
        env: &Env,
        parts: Sequence<Part>,
        site: &Node,
    ) -> Check<Data> {
        let sequence = parts.lower(|piece| {
            Ok(match piece {
                Piece::Group(group) => self.parser_action(env, group, site)?,
                Piece::Call(key, head) => self.lookup(env, &key, &head)?,
                Piece::Primitive(Atom::Word) => self.parse_function("word", site)?,
                Piece::Primitive(Atom::Rest) => self.parse_function("rest", site)?,
                Piece::Primitive(Atom::Token(token)) => {
                    let f = self.parse_function("token", site)?;
                    self.supply(env, f, Data::literal(Value::Text(token)), site)?
                }
                Piece::Primitive(Atom::Rule(_)) => return Err(unsupported(site)),
            })
        })?;
        Ok(Data::RuleAction(Rc::new(sequence)))
    }

    pub(in super::super) fn parse_sequence(
        &mut self,
        env: &Env,
        sequence: &Action,
        site: &Node,
    ) -> Check<Data> {
        let mut slots = Vec::new();
        for (name, parser) in &sequence.items {
            let value = self.supply(env, parser.clone(), Data::unit(), site)?;
            if matches!(value, Data::Never(_)) {
                return Ok(value);
            }
            slots.push((name.clone(), value));
        }
        Ok(match sequence.output.collect(slots) {
            Captures::Unit => Data::unit(),
            Captures::Single(value) => value,
            Captures::Record(fields) => Data::Record(None, Rc::new(fields.into_iter().collect())),
        })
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
        Rc::make_mut(&mut sequence).output = Output::Record;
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
