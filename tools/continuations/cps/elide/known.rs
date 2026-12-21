//! Compile bounded scalar computations to a shared first-order graph. The key
//! for a body is its lexical lambda and an optional known callback. No
//! scalar value enters the key. Unresolved sites keep their original evaluator.
use super::super::{Primitive, Value, Word, lower::Join};
use super::{Binding, Block, Entry, Op, direct::Summary};

mod selection;
use selection::Table;
pub use selection::{Path, Target};

#[derive(Default)]
pub struct Plan {
    sites: Vec<Site>,
    tables: Vec<Table>,
    positions: Vec<usize>,
    pub nodes: Vec<Node>,
}

#[derive(Clone, Copy, Default)]
pub enum Site {
    #[default]
    Ordinary,
    Call {
        body: Operand,
        scalar: bool,
    },
    Closed(usize),
    Select(usize),
}

// Leaves live in the instruction that uses them. Only a compound
// computation needs an entry and a dispatch through the graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Small(i64),
    Literal(usize),
    Param,
    Expr(usize),
    Suspend(usize),
}

impl Operand {
    fn may_suspend(self) -> bool {
        matches!(self, Self::Suspend(_))
    }
}

#[derive(Clone, Copy)]
pub enum Node {
    Binary(Primitive, Operand, Operand),
    Branch(Operand, Operand, Operand),
    Call { body: Operand, arg: Operand },
    Enter(Operand),
    Send { join: usize, payload: Operand },
}

impl Node {
    fn may_suspend(self) -> bool {
        match self {
            Self::Binary(_, x, y) => x.may_suspend() || y.may_suspend(),
            Self::Branch(c, x, y) => c.may_suspend() || x.may_suspend() || y.may_suspend(),
            Self::Call { body, arg } => body.may_suspend() || arg.may_suspend(),
            Self::Enter(body) => body.may_suspend(),
            Self::Send { .. } => true,
        }
    }
}

impl Plan {
    pub fn at(&self, pc: usize) -> Site {
        self.sites.get(pc).copied().unwrap_or_default()
    }

    pub(super) fn build(
        source: &[Op],
        blocks: &[Block],
        refs: &[Binding],
        summaries: &[Option<Summary>],
        choices: Option<(&mut [Join], super::super::lower::Analysis)>,
    ) -> Self {
        let n = source.len();
        let mut plan = Self {
            sites: vec![Site::Ordinary; n],
            tables: Vec::new(),
            positions: Vec::new(),
            nodes: Vec::new(),
        };
        let mut compiler = Compiler {
            source,
            blocks,
            refs,
            origins: Vec::with_capacity(n),
            versions: (0..n).map(|_| Vec::new()).collect(),
            nodes: &mut plan.nodes,
        };
        let mut closed = Vec::with_capacity(n);
        let mut pending =
            choices.map(|(joins, analysis)| (selection::Pending::new(n, analysis), joins));
        for (pc, op) in source.iter().enumerate() {
            // Collapse chains of already evaluated aliases once. A branch
            // selecting a function is a dynamic value even if both arms are pure.
            let origin = match refs[pc] {
                Binding::Bound(i) => compiler.origins[i],
                _ => pc,
            };
            compiler.origins.push(origin);
            let mut independent = false;
            if matches!(blocks[pc].entry, Entry::Direct) {
                match *op {
                    Op::Lit(_) => independent = true,
                    Op::Pair(x, y) => independent = closed[x] && closed[y],
                    Op::Branch(c, x, y) => independent = closed[c] && closed[x] && closed[y],
                    Op::App(f, x) => {
                        if let Some(id) = compiler.lambda(f) {
                            let cb = compiler.lambda(x);
                            if (cb.is_some() || summaries[x].is_some_and(Summary::is_scalar))
                                && let Some(body) = compiler.body(id, cb)
                            {
                                plan.sites[pc] = Site::Call {
                                    body,
                                    scalar: cb.is_none(),
                                };
                                independent = cb.is_some() || closed[x];
                            }
                        }
                    }
                    Op::LetE(x, y) if closed[y] && compiler.lambda(x).is_some() => {
                        // The suffix reads no slot from its caller. Omit only
                        // lambda construction and strict aliases, never a call.
                        plan.sites[pc] = Site::Closed(match plan.sites[y] {
                            Site::Closed(end) => end,
                            _ => y,
                        });
                        independent = true;
                    }
                    _ => (),
                }
            }
            if let Some((pending, _)) = &mut pending {
                pending.record(&compiler, pc, op);
            }
            closed.push(independent);
        }
        // Static entries have priority over speculative versions.
        if let Some((pending, joins)) = pending {
            compiler.select(pending, summaries, joins, &mut plan.sites, &mut plan.tables);
        }
        plan
    }
}

const VERSIONS_PER_LAMBDA: usize = 4;

#[derive(Clone, Copy)]
struct Key {
    lambda: usize,
    callback: Option<usize>,
}

struct Version {
    callback: Option<usize>,
    entry: Option<Operand>,
}

struct Compiler<'a> {
    source: &'a [Op],
    blocks: &'a [Block],
    refs: &'a [Binding],
    origins: Vec<usize>,
    versions: Vec<Vec<Version>>,
    nodes: &'a mut Vec<Node>,
}

impl Compiler<'_> {
    fn lambda(&self, pc: usize) -> Option<usize> {
        let id = self.origins[pc];
        (matches!(self.source[id], Op::Lam(_)) && !matches!(self.refs[id], Binding::Captures))
            .then_some(id)
    }

    fn target(&self, pc: usize, key: Key) -> Option<usize> {
        match self.refs[pc] {
            Binding::Formal(owner) if owner == key.lambda => key.callback,
            _ => self.lambda(pc),
        }
    }

    fn body(&mut self, lambda: usize, callback: Option<usize>) -> Option<Operand> {
        let versions = &mut self.versions[lambda];
        if let Some(v) = versions.iter().find(|v| v.callback == callback) {
            return v.entry;
        }
        if versions.len() == VERSIONS_PER_LAMBDA {
            return None;
        }
        let Op::Lam(body) = self.source[lambda] else {
            unreachable!()
        };
        // A pending or failed translation is also memoized. Nested calls
        // can finish shared versions before the enclosing attempt fails.
        let index = versions.len();
        versions.push(Version {
            callback,
            entry: None,
        });
        let entry = self.expr(body, Key { lambda, callback });
        self.versions[lambda][index].entry = entry;
        entry
    }

    fn expr(&mut self, pc: usize, key: Key) -> Option<Operand> {
        let node = match self.source[pc] {
            Op::Var(_)
                if matches!(self.refs[pc], Binding::Formal(i) if i == key.lambda)
                    && key.callback.is_none() =>
            {
                return Some(Operand::Param);
            }
            Op::Lit(_) | Op::Var(_) => {
                // Only literal captures can be reconstructed without the
                // closure environment. Do not re-evaluate a binding's RHS.
                let i = self.origins[pc];
                let Op::Lit(ref w) = self.source[i] else {
                    return None;
                };
                if let Word::Scalar(Value::Num(n)) = w
                    && let Ok(n) = i64::try_from(n)
                {
                    return Some(Operand::Small(n));
                }
                return Some(Operand::Literal(i));
            }
            Op::Request(_, x) => {
                let Entry::Then { join, .. } = self.blocks[pc].entry else {
                    unreachable!()
                };
                Node::Send {
                    join,
                    payload: self.expr(x, key)?,
                }
            }
            Op::Pair(x, y) => Node::Binary(
                self.blocks[pc].binary?,
                self.expr(x, key)?,
                self.expr(y, key)?,
            ),
            Op::Branch(c, x, y) => {
                Node::Branch(self.expr(c, key)?, self.expr(x, key)?, self.expr(y, key)?)
            }
            Op::App(f, x) => {
                let id = self.target(f, key)?;
                if let Some(cb) = self.target(x, key) {
                    Node::Enter(self.body(id, Some(cb))?)
                } else {
                    let arg = self.expr(x, key)?;
                    Node::Call {
                        body: self.body(id, None)?,
                        arg,
                    }
                }
            }
            _ => return None,
        };
        let i = self.nodes.len();
        self.nodes.push(node);
        Some(if node.may_suspend() {
            Operand::Suspend(i)
        } else {
            Operand::Expr(i)
        })
    }
}
