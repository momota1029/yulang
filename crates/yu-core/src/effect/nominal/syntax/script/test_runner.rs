//! §2.3. Compile all test bindings once, then enter the checked image
//! separately for each binding and its resolved initializer dependencies.
use super::super::{modules, source_span};
use super::*;
use std::path::Path;

pub struct TestSuite {
    script: Script,
    plan: Plan,
}

pub struct TestBinding {
    pub name: String,
    position: usize,
    declaration: Node,
}

impl Prelude {
    /// Like compile_at with test enabled, but each run has one binding
    /// as its root instead of executing the whole linked stream.
    pub fn compile_tests_at(&self, text: Arc<str>, file: Option<&Path>) -> Check<TestSuite> {
        let mut plan = Plan::default();
        let script = self.compile_reporting(
            self.surface_at(text.clone(), file, None)?,
            Entry::new(file, Some(&text)),
            true,
            None,
            Some(&mut plan),
            None,
        )?;
        Ok(TestSuite { script, plan })
    }
}

impl TestSuite {
    pub fn warnings(&self) -> &[Warning] {
        self.script.warnings()
    }

    pub fn run(
        mut self,
        depth: usize,
        mut report: impl FnMut(&TestBinding, Result<(), RunError>, &[u8]),
    ) {
        let mut selected = vec![false; self.plan.edges.len()];
        let mut pending = Vec::new();
        let mut reached = Vec::new();
        for case in &self.plan.cases {
            // Function headers and literal bindings need no initialization.
            // Reaching a function from a computation still pulls in the
            // values captured by its body, including recursive groups.
            if self.plan.gates[case.position].is_none() {
                report(case, Ok(()), &[]);
                continue;
            }
            pending.push(case.position);
            while let Some(i) = pending.pop() {
                if !selected[i] {
                    selected[i] = true;
                    reached.push(i);
                    if let Some(block) = &self.plan.gates[i] {
                        self.script.steps[block.start] = Step::Jump(block.start + 1);
                    }
                    pending.extend(self.plan.edges[i].iter().copied());
                }
            }
            // Keep absolute addresses of handlers, calls and source sites.
            // Only the target of the jump before each initializer changes.
            let mut out = Vec::new();
            let result = self.script.run(&mut out, depth).map(|_| ());
            report(case, result, &out);
            for i in reached.drain(..) {
                selected[i] = false;
                if let Some(block) = &self.plan.gates[i] {
                    self.script.steps[block.start] = Step::Jump(block.end);
                }
            }
        }
    }
}

impl TestBinding {
    pub fn excerpt(&self) -> String {
        let file = self.declaration.ancestors().last().unwrap();
        let range = self.declaration.text_range();
        source_span(
            &file.text().to_string(),
            usize::from(range.start()),
            usize::from(range.end()),
        )
    }
}

#[derive(Default)]
pub(super) struct Plan {
    cases: Vec<TestBinding>,
    edges: Vec<Vec<usize>>,
    gates: Vec<Option<std::ops::Range<usize>>>,
}

impl Plan {
    pub fn start(&mut self, position: usize, steps: &mut Vec<Step>) {
        self.gates.resize(position + 1, None);
        self.gates[position] = Some(steps.len()..steps.len());
        steps.push(Step::Jump(steps.len() + 1));
    }

    pub fn end(&mut self, position: usize, steps: &mut [Step]) {
        let block = self.gates[position].as_mut().unwrap();
        block.end = steps.len();
        steps[block.start] = Step::Jump(block.end);
    }

    pub fn finish(&mut self, link: &modules::Link) {
        self.cases = link
            .test_cases()
            .into_iter()
            .map(|(position, name, declaration)| TestBinding {
                name,
                position,
                declaration,
            })
            .collect();
        self.edges = link.test_edges();
        self.gates.resize(self.edges.len(), None);
    }
}
