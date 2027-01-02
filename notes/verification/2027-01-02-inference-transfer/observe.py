"""Add transfer detail to the previous scheduling study in a disposable archive."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
base = here.parent / '2027-01-02-inference-ready'
root = Path(sys.argv[1]).resolve(strict=True)
subprocess.run([sys.executable, '-B', base/'observe.py', root], check=True)
src = root/'crates/yu-core/src'
script = src/'effect/nominal/syntax/script'
rows = script/'rows'


def edit(path, before, after):
    text = path.read_text()
    assert text.count(before) == 1, (path, before)
    path.write_text(text.replace(before, after))


def append(name, source):
    with (rows/(name+'.rs')).open('a') as f:
        f.write('\n'+source+'\n')


# Keep the detailed run, omit the previous study's separate timers.
edit(src/'ready_probe.rs', '    if ACTIVE.replace(true) {', '''
    if !TRACE.get() { let _ = (first,len); return f(); }
    if ACTIVE.replace(true) {''')
append('graph/arrays', '''
impl Graph {
    pub(in super::super) fn transfer_cells(&self) -> usize {
        self.sequence_cells.iter().filter(|c|
            c.supplied_list || self.ports[c.id].sequence.required()).count()
    }
}''')
append('graph/shared', '''
impl Captures {
    pub(in super::super) fn trace_slots(&self) {
        for (&(owner, id), dest) in &self.roots.values {
            eprint!(" {owner}.{id}.{dest}");
        }
    }

    pub(in super::super) fn transfer_stats(&self) -> [usize; 12] {
        let owners: BTreeSet<_> = self.roots.values.keys().chain(self.roots.tails.keys())
            .map(|p| p.0).collect();
        [owners.len(), self.roots.values.len(), self.roots.tails.len(), self.shapes.len(),
         self.values.len(), self.tails.len(), self.limits.len(), self.repeated.len(),
         self.roots.demanded.len(), self.roots.heads.len(), self.captured_centers.len(),
         self.tails.iter().filter(|(_,g,v)| g.is_some() || !v.is_empty()).count()]
    }
}''')
append('graph', '''
impl Graph {
    pub(super) fn transfer_stats(&self, d:&Driver<'_>, schemes:&[Scheme]) {
        let chosen = self.result_calls.as_ref().map_or(0, |v| v.iter().filter(|r|
            r.choice.is_some() || (self.initializer.is_some_and(|id| self.is_arrow(id))
                && r.path.is_empty())).count());
        let selection = d.cps.is_some() && self.methods.iter().any(|(_,m)|
            !matches!(m, MethodPlan::Effect(_)));
        let fields = [self.sequence_cells.len(), self.transfer_cells(), self.casts.is_some() as usize,
            self.result_calls.is_some() as usize, chosen, self.local_result_plans.is_some() as usize,
            self.local_result_plans.as_ref().map_or(0, |v| v.len()), selection as usize];
        assert_eq!(self.can_record(d), fields.iter().all(|&x| x==0));
        eprint!("detail");
        for v in fields { eprint!(" {v}"); }
        for s in schemes {
            let header = [s.stored.is_some() as usize, s.captures.is_some() as usize,
                s.saved.is_some() as usize, s.weak_names.len()];
            assert_eq!(s.closed_header(),header.iter().all(|&x| x==0));
            for v in header.into_iter().chain(s.captures.as_ref().map_or([0;12],
                |c| c.transfer_stats())) { eprint!(" {v}"); }
        }
        eprintln!();
    }
}''')
edit(rows/'source.rs','    eprintln!("portable {}",', '''    if let ([f], [s]) = (fs, schemes.as_slice()) && let Some(c) = &s.captures {
        let root = f.body.ancestors().last().unwrap();
        let file = d.link.and_then(|l| l.documentation_program(&root)).map_or("-", |m| m.file());
        let span = f.body.text_range();
        eprint!("origin {file} {} {} {}", u32::from(span.start()), u32::from(span.end()),
                d.decisions.reference_keys.borrow().len());
        c.trace_slots();
        eprintln!();
    }
    graph.transfer_stats(d, &schemes);
    eprintln!("portable {}",''')
# Use the importer's exhaustive count of changes, including non-site state.
edit(rows/'library.rs','fn library_sites(', 'pub(super) fn library_sites(')
append('imported/sites', '''
impl Decisions {
    pub(in super::super) fn trace_counts(&self) -> [usize;26] {
        let [n,p,a,o] = self.transfer_counts();
        [n,p,a,o, self.construction_casts.len(), self.result_members.len(),
         self.local_groups.len(), self.field_checks.len(), self.reference_checks.len(),
         self.enum_lists.len(), self.top_lists.len(), self.top_cells.len(),
         self.binding_arrows.len(), self.float_cells.len(), self.column_plans.len(),
         self.buffered_plans.len(), self.method_plans.len(), self.fixed_roles.len(),
         self.display_plans.len(), self.keyed_plans.len(), self.operand_plans.len(),
         self.callback_inputs.len(), self.receiver_plans.len(), self.reference_keys.borrow().len(),
         self.numbers.len(), self.lambdas.len()]
    }
    pub(in super::super) fn transfer_counts(&self) -> [usize;4] {
        let c = self.counts();
        [c.numeric,c.plans,c.arguments,c.other]
    }
}''')
edit(script/'rows.rs','    let result = source::component(self, &members, schedule, &mut buffers);',
     '''    let old = detail.then(|| self.decisions.trace_counts());
    let result = source::component(self, &members, schedule, &mut buffers);
    if let Some(old) = old {
        eprint!("writes");
        for (a,b) in old.into_iter().zip(self.decisions.trace_counts()) {
            eprint!(" {}", b as i64 - a as i64);
        }
        eprintln!();
    }''')
# Make the isolated operation available only to the linked research binary.
(rows/'imported/experiment.rs').write_text((here/'experiment.rs').read_text())
append('imported','pub mod experiment;')
append('../rows','pub use imported::experiment;')
append('../../script','pub use rows::experiment;')
