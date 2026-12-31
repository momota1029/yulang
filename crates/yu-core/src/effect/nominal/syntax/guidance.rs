//! Presentation for a rejected form. Keep the existing cause and byte
//! range available to clients. A specific explanation needs evidence
//! from the check that rejected the program.
use super::{Cause, Diagnostic, K, Node, SyntaxDetail, error, unsupported};
use yu_syntax::ExpectedSyntax;

// §5.3.
const ONE_REQUEST: &str = "If a `catch` already covers it, its arm must also handle what runs after `k`, because a handler receives one request.";

// §3c. The language handles these operations with its own forms.
fn outside(name: &str) -> Option<String> {
    Some(match name {
        "return" => "`return` leaves the nearest `sub:` that is still running, and there is none here. Give the function a `sub:` body, as in `my f x = sub: return x`.".into(),
        "last" | "next" | "redo" => format!(
            "`{name}` acts on the nearest `for` that is still running, and there is none here. Use it in the body of a `for`, or in a function that such a body calls."
        ),
        _ => return None,
    })
}

fn indented_example(header: &str, body: &str) -> String {
    let mut example = String::new();
    let mut indent = "";
    for line in header.lines() {
        indent = &line[..line.len() - line.trim_start_matches([' ', '\t']).len()];
        example.push_str("    ");
        example.push_str(line);
        example.push('\n');
    }
    format!("{example}    {indent}    {body}")
}

fn type_arguments(count: usize) -> String {
    match count {
        0 => "no type arguments".into(),
        1 => "1 type argument".into(),
        n => format!("{n} type arguments"),
    }
}

impl Diagnostic {
    /// A value type needs every argument of its head (spec 4.2).
    pub(super) fn type_arity(site: &Node, takes: usize, written: usize) -> Self {
        let head: String = site
            .children_with_tokens()
            .take_while(|part| part.kind() != K::TypeApplyArgument)
            .map(|part| part.to_string())
            .collect();
        Self {
            syntax_detail: Some(Box::new(SyntaxDetail::TypeArguments {
                head: head.trim().into(),
                takes,
                written,
            })),
            ..error(site, Cause::Arity)
        }
    }

    /// The named constructor is known at both the declaration check and
    /// the point where a generic console operation selects Display.
    pub(super) fn missing_display(site: &Node, owner: &str) -> Self {
        Self {
            constructor: Some(owner.into()),
            ..unsupported(site)
        }
    }

    /// The cause as a client shows it. A mark counts declarations, so
    /// its numbers mean nothing outside the compiler.
    pub fn summary(&self) -> String {
        match (&self.cause, &self.operation) {
            (Cause::ModuleLoad(problem), _) => match problem.as_ref() {
                #[cfg(not(target_family = "wasm"))]
                super::ModuleError::Realm(why) => why.to_string(),
                super::ModuleError::RemoteNeedsFile(library) => format!(
                    "remote library {library} needs a file on disk. Save the source and run 'yuami fetch FILE' with the native CLI"
                ),
                super::ModuleError::MissingBand(path) => {
                    format!("band source not found: {}", path.display())
                }
                super::ModuleError::BandConflict(path) => format!(
                    "{} cannot be both a child module and a band root",
                    path.display()
                ),
                _ => format!("{:?}", self.cause),
            },
            (Cause::UnknownInfix(name), _) => {
                format!("no visible infix operator named `{name}` for `like`")
            }
            (Cause::CyclicInfixReference(name), _) => {
                format!("cyclic `like` reference to `{name}`")
            }
            (Cause::ShallowStringLine { actual, expected }, _) => {
                format!("string line indented by {actual}, expected at least {expected}")
            }
            (Cause::MissingYumarkBody { .. }, _) => {
                "expected an indented Yumark body after `:`".into()
            }
            (Cause::Unhandled(_), Some(name)) => format!("Unhandled({name:?})"),
            (cause, _) => format!("{cause:?}"),
        }
    }

    /// The typesetting preview and export each present a single message.
    pub fn yumark_body_message(&self, english: bool) -> Option<String> {
        let Cause::MissingYumarkBody { header, .. } = &self.cause else {
            return None;
        };
        if english {
            Some(format!("{}\n{}", self.summary(), self.unsupported_hint()?))
        } else {
            Some(format!(
                "「:」の後に本文が必要です。空行を除く最初の行を、コマンドの行より深く字下げしてください。\n{}",
                indented_example(header, "本文")
            ))
        }
    }

    pub(super) fn syntax_hint(&self) -> Option<String> {
        if self.cause != Cause::Syntax {
            return None;
        }
        Some(match self.syntax_detail.as_deref() {
            Some(SyntaxDetail::Expected(item)) => format!("expected {}", expected(*item)),
            Some(SyntaxDetail::Message(message)) => (*message).into(),
            Some(SyntaxDetail::ConflictingFixity(name)) => {
                format!("conflicting operator fixity for `{name}`")
            }
            None if self.range.is_empty() => "incomplete syntax".into(),
            None | Some(SyntaxDetail::TypeArguments { .. }) => "unexpected syntax".into(),
        })
    }

    /// Shared by the CLI, editor and preview. No parsing or formatting
    /// work is needed on the successful compilation path.
    pub fn unsupported_hint(&self) -> Option<String> {
        let form = match &self.cause {
            Cause::Syntax => return self.syntax_hint(),
            Cause::UnknownInfix(_) => return Some(
                "Declare or import an infix operator, or give both binding powers explicitly.".into()),
            Cause::CyclicInfixReference(_) => return Some(
                "Give one operator in the cycle explicit binding powers or refer to an infix outside the cycle.".into()),
            Cause::ShallowStringLine { .. } => return Some(
                "Indent each nonblank line at least as far as the closing quotes, or move the closing quotes to the left.".into()),
            Cause::Arity => {
                let SyntaxDetail::TypeArguments {
                    head,
                    takes,
                    written,
                } = self.syntax_detail.as_deref()?
                else {
                    return None;
                };
                return Some(format!(
                    "`{head}` takes {}, but {} written here.",
                    type_arguments(*takes),
                    match written {
                        0 => "none are".into(),
                        1 => "1 is".into(),
                        n => format!("{n} are"),
                    }
                ));
            }
            Cause::RefutableParameter => return Some(
                "This pattern can fail. Use a case expression with an arm for the remaining values.".into()),
            Cause::MissingYumarkBody { header, .. } => {
                return Some(format!(
                    "Indent the first nonblank line more than the command line.\n{}",
                    indented_example(header, "Text")
                ));
            }
            Cause::InconsistentKinds {
                expected,
                actual,
                first,
            } => {
                return Some(format!(
                    "This use needs kind `{expected}`, but the type has kind `{actual}`. Check the number of type arguments and the earlier use at bytes {first:?}."
                ));
            }
            Cause::UnresolvedResult(member) => {
                return Some(format!(
                    "The result of `{member}` must determine its implementation. Annotate the binding with a concrete result type."
                ));
            }
            Cause::ValueMember(member) => {
                return Some(format!(
                    "A receiver-free member needs at least one argument. Use `our {member}: () -> 'a` and call it with `()`."
                ));
            }
            Cause::Ambiguous(member) if self.shape.is_some() => {
                let types = &self.shape.as_ref()?.actual;
                return Some(format!(
                    "The receiver is a union, and each of `{types}` has its own `{member}`. Bind the receiver with an annotation to choose one, as in `my x: int = value`."
                ));
            }
            Cause::MissingImpl { method, receiver } if method.contains("::") => {
                return Some(format!(
                    "No implementation of `{method}` matches result parameter `{receiver}`. Check the result type and the available implementations."
                ));
            }
            Cause::Unhandled(_) => {
                let name = self.operation.as_ref()?;
                if name.as_ref() == "std::control::task::task" {
                    return Some("The task effect needs a running scheduler. Wrap the computation in `std::control::task::run:` so that `fork()` and `yield()` have a queue.".into());
                }
                if !name.contains("::") {
                    return outside(name);
                }
                return Some(format!(
                    "No handler receives this `{name}`. Wrap the computation in a `catch` with an arm for `{name}`. {ONE_REQUEST}"
                ));
            }
            Cause::UndeclaredEffect(name) if name == "return" => {
                return Some(
                    "A function here can still perform `return`, but its declared type does not allow it. Give the function a `sub:` body, as in `my f x = sub: return x`.".into(),
                );
            }
            Cause::UndeclaredEffect(name) => {
                return Some(format!(
                    "A function here can still perform `{name}`, but its declared type does not allow it. Handle it inside the function, or declare `[{name}]` before the result type. A method takes its row from the role, or from a `type` of the implementation. {ONE_REQUEST}"
                ));
            }
            Cause::UnhandledLabel(name) => return outside(name),
            Cause::Unsupported(form) => form,
            _ => return None,
        };
        if let Some(name) = &self.constructor {
            return Some(format!(
                "No Display implementation is available for `{name}`. Print a field or define `impl Display {name}` with a `show` member."
            ));
        }
        Some(match form {
            K::MlArgument | K::CallTail | K::ColonApplicationTail =>
                "This call cannot use the argument in this form. Check the parameter types and the number of arguments. Bind a nested argument to a name to check it separately.",
            K::FieldTail =>
                "This field or method cannot be selected here. Check the receiver type, the field name and the implementations in scope.",
            K::IndexTail =>
                "This indexing operation cannot be compiled for the current value. Check the collection type and the index type.",
            K::OperatorChain =>
                "The compiler cannot combine these calls or operators. Bind the intermediate expressions to names and check their types separately.",
            K::StringLiteral =>
                "Check the string delimiters and escapes. A Unicode escape such as `\\u{22}` must denote a scalar value outside the surrogate range.",
            K::TypeExpression | K::ParenthesizedTypeGroup | K::TypeApplyArgument =>
                "This type cannot be used in this position. Check the number of arguments to each type constructor and group nested applications with parentheses.",
            K::BracketRow =>
                "This effect row cannot be used here. Check the effect names and where the row variables are bound.",
            K::EnumVariant =>
                "This constructor declaration cannot be compiled. Check the payload fields and the type arguments on recursive occurrences.",
            K::UsePath | K::UseDeclaration =>
                "This import form cannot be resolved here. Check the module path, exported names and aliases.",
            K::RoleDeclaration | K::ImplDeclaration =>
                "Check the role parameters and member signatures. A member without a receiver must take at least one argument, which may be unit.",
            K::Pattern | K::CaseExpression =>
                "The compiler cannot match this pattern here. Check the constructor, its fields and the type of the matched value.",
            K::LambdaExpression =>
                "This function cannot be compiled in this position. Check the parameter types and the effects allowed by the caller.",
            _ => "This form is recognized by the parser but cannot be compiled in this context. Isolate the indicated expression to check its types and effects.",
        }.to_owned())
    }
}

fn expected(item: ExpectedSyntax) -> &'static str {
    use ExpectedSyntax::*;
    match item {
        Expression => "an expression",
        DelimitedSequenceSeparator => "a separator",
        OpeningBrace => "`{`",
        Arrow => "an arrow",
        ClosingParenthesis => "`)`",
        ClosingBracket => "`]`",
        ClosingBrace => "`}`",
        Identifier => "an identifier",
        Pattern => "a pattern",
        TypeExpression => "a type",
        Statement => "a statement",
        YumarkDocument => "a Yumark document",
        CommandArgument => "a command argument",
        Condition => "a condition",
        BodyIntroducer => "the start of a body",
        Destination => "a destination",
        ClosingDelimiter => "a closing delimiter",
        SectionClose => "the end of a section",
        QuoteForm => "a quoted form",
        Terminator => "a terminator",
    }
}
