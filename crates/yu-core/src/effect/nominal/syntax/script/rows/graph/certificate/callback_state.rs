//! Export both formal row ports. Preserve the callback's mask even
//! when its visible operations disappear from the final result.
use super::*;
use std::fmt::Write;

impl Graph {
    pub(in super::super::super) fn transfers(
        &self,
        params: &HashMap<String, Id>,
        actual: &[CallbackRoute],
    ) -> Option<Box<str>> {
        let port = |name: &String| Some(self.ports[*params.get(name)?].arrow?.latent);
        let mut ports: Vec<_> = params.keys().filter_map(port).collect();
        ports.sort_unstable();
        let mut edges: Vec<_> = self
            .forwarded
            .iter()
            .flat_map(|(&dest, srcs)| srcs.iter().map(move |&src| (dest, src)))
            .collect();
        edges.sort_unstable();
        let mut moves = Vec::new();
        for route in actual {
            for src in &route.sources {
                moves.push((port(&route.name)?, port(src)?));
            }
        }
        Some(format!("⟨{edges:?},{ports:?},{moves:?}⟩").into_boxed_str())
    }

    pub(in super::super) fn callback_state(&self, root: Id, ty: &Ty) -> Option<Box<CallbackState>> {
        if self.members != [root]
            || self.template.is_some()
            || !self.operations.is_empty()
            || !self.row_roots.is_empty()
            || !self.value_roots.is_empty()
            || !self.shared.is_empty()
        {
            return None;
        }
        let Ty::Arrow(left, first, rest) = ty else {
            return None;
        };
        let Ty::Arrow(right, last, _) = rest.as_ref() else {
            return None;
        };
        if !first.result.is_empty() || last.result.len() != 2 {
            return None;
        }
        let a = self.ports[root].arrow?;
        let b = self.ports[a.output].arrow?;
        let callback_first = matches!(left.as_ref(), Ty::Arrow(..));
        let (f, x, cb_row, arg_row) = if callback_first {
            (left, a.input, first, last)
        } else {
            (right, b.input, last, first)
        };
        let Ty::Arrow(domain, latent, _) = f.as_ref() else {
            return None;
        };
        let [Atom::Import(cb, mask, uses)] = latent.result.as_slice() else {
            return None;
        };
        let [(arg, grant)] = arg_row.arguments.as_ref() else {
            return None;
        };
        let computation = if callback_first { b.input } else { a.input };
        if !cb_row.arguments.is_empty()
            || !latent.arguments.is_empty()
            || !uses.is_empty()
            || !matches!(domain.as_ref(),Ty::Output(v,b) if v.is_empty() && *b==Bound::UNIT)
            || self.ports[x].arrow?.latent != *cb
            || *cb == *arg
            || self.grants.get(cb).cloned().unwrap_or_default() != *mask
            || self.computations.get(&computation) != Some(arg)
            || self.grants.get(arg) != Some(grant)
        {
            return None;
        }
        let cut = |id| {
            last.result.iter().find_map(|atom| match atom {
                Atom::Return(i, Transport::Call, keys, None) if i == id => Some(keys),
                _ => None,
            })
        };
        let graph = format!(
            "{cb},{arg},{},{},{:?},{:?},{:?}",
            a.latent,
            b.latent,
            self.report_edges(),
            cut(cb)?,
            cut(arg)?
        );
        Some(Box::new(CallbackState {
            callback_first,
            callback: mask.permission.clone(),
            action: grant.permission.clone(),
            graph,
            source: None,
            payload_source: None,
        }))
    }
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace CallbackChecks\nopen Fresh.Effect CollectorCheck\n");
    for (i, (param, expected)) in [
        ("f", 42),
        ("f: () -> [ask] int", 7),
        ("f: () -> [_] int", 7),
    ]
    .into_iter()
    .enumerate()
    {
        for reverse in [false, true] {
            let args = |f: &str, x: &str| {
                if reverse {
                    format!("{x},{f}")
                } else {
                    format!("{f},{x}")
                }
            };
            let id = 2 * i + usize::from(reverse);
            let decl = format!(
                "act ask:
    our get: () -> int
    our next_value: () -> int
our h({})=catch x:
    ask::get(), k -> h({})
    ask::next_value(), j -> h({})",
                args(param, "x:[ask] _"),
                args("f", "k (f ())"),
                args("f", "j 7")
            );
            let open = prelude.compile_script(decl.as_str().into()).unwrap();
            let h = &open.schemes()[0].1;
            let report = h
                .callback_state
                .as_ref()
                .unwrap_or_else(|| panic!("{id}: {h:?}"));
            let source = report
                .source
                .as_ref()
                .unwrap_or_else(|| panic!("{id}: {report:?}"));
            let graph = &report.graph;
            let test = format!(
                "{decl}
my read () = ask::next_value()
catch h({}): ask::next_value(), j -> j 42",
                args("read", "ask::get()")
            );
            let code = prelude.compile_script(test.into()).unwrap();
            assert_eq!(code.schemes()[0].1.callback_state.as_ref(), Some(report));
            assert_eq!(
                code.run(&mut Vec::new(), 128).unwrap(),
                [expected.to_string()]
            );
            writeln!(
                proof,
                "def r{id} : CallbackState.Report := ⟨{source},{graph}⟩
theorem ok{id} : r{id}.check = true := by decide +kernel
example : ({{ r{id} with argRemoved := [] }}).check = false := by decide +kernel
theorem least{id} {{n : Nat}} (cb arg out : Row n) (hit : arg (raw (key r{id}.source.trigger))) :
    r{id}.source.Covers cb arg out ↔ ∀ o, r{id}.forced cb arg r{id}.result o → out o :=
  r{id}.principal ok{id} cb arg out hit
theorem observed{id} :
    (r{id}.source.invoke (n := 0) (.ask (raw (key r{id}.source.answer)) 0 .ret)
      (.ask (raw (key r{id}.source.trigger)) 0 .ret) 3).handle
      (raw (key r{id}.source.answer)) (fun _ => true) Trace.ret (fun _ k => k 42) =
      .ret (some {expected}) := by rfl
#print axioms CallbackChecks.least{id}
#print axioms CallbackChecks.observed{id}"
            )
            .unwrap();
        }
    }
    for (i, (next, expected)) in [("g,f,r", 60706), ("g,r,f", 60708), ("g,g,r", 60707)]
        .into_iter()
        .enumerate()
    {
        let src = format!(
            "act ask:
    our get: () -> int
our h(f,g,r,x:[ask] _)=catch x: ask::get(), k -> h({next},k (f 5))
my run a b c=h((\\x -> x+a),(\\x -> x+b),(\\x -> x+c),ask::get()*10000+ask::get()*100+ask::get())
run 1 2 3"
        );
        let code = prelude.compile_script(src.into()).unwrap();
        let table = code.schemes()[0].1.transfers.as_ref().unwrap();
        assert_eq!(
            code.run(&mut Vec::new(), 128).unwrap(),
            [expected.to_string()]
        );
        writeln!(
            proof,
            "def table{i} : CallbackState.Transfer.Report := {table}
theorem moves{i} : table{i}.check = true := by decide +kernel
example : ({{table{i} with edges := []}}).check = false := by decide +kernel
#print axioms CallbackChecks.moves{i}"
        )
        .unwrap();
    }
    proof.push_str("end CallbackChecks\n");
}
