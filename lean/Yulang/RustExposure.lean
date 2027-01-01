import Yulang.ExposureTrial
import Yulang.RegionSwitch

/-!
# Render the proved queue update and transitions for Graph

The plan for each shape and polarity is shared with `move_eq`.
Array projections, the spelling of instructions, Rust compilation,
allocation and the extraction of the original layout remain trusted.
`Exposure.Replay` checks the results on actual solver histories.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Native

open PackedDispatch.Rust (program Command Value)
open WeakDisplays (Role)

private def lane (m : Mode) := toString (column m)

private def sourceBit (r : Role) := toString (bit r).toNat

private def action (pad : String) (a : Action) :=
  let add := fun i => "push(" ++ i ++ ", " ++ lane a.2 ++ ");\n"
  let each := fun coll => pad ++ "for &j in " ++ coll ++ " {\n" ++ pad ++ "    " ++ add "j" ++ pad ++ "}\n"
  match a.1 with
  | .fromRoot => pad ++ add "g.value_root(i)"
  | .predecessors => each "&g.before[i]"
  | .alternatives =>
    pad ++ "if let Some(bounds) = g.product_bounds.get(&i) {\n" ++
    pad ++ "    for &j in bounds {\n" ++ pad ++ "        " ++ add "j" ++
    pad ++ "    }\n" ++ pad ++ "}\n"
  | .input => pad ++ add "arrow.input"
  | .output => pad ++ add "arrow.output"
  | .child => pad ++ add "child"
  | .fields => each "fields.values()"
  | .named => pad ++ "for (key, &j) in fields {\n" ++
    pad ++ "    if g.exposes(i, key) {\n" ++ pad ++ "        " ++ add "j" ++
    pad ++ "    }\n" ++ pad ++ "}\n"

private def casesFor (pad : String) (positive : Bool) :=
  let steps := fun tag => String.join ((plan positive tag).map (action (pad ++ "    ")))
  let endCase := if (plan positive .atom).isEmpty then "" else
      pad ++ "} else if !skip {\n" ++ steps .atom
  pad ++ "if let Some(arrow) = g.arrow_at(i) {\n" ++ steps .arrow ++
  pad ++ "} else if let Some(child) = g.list_center(i) {\n" ++ steps .child ++
  pad ++ "} else if let Some(&(_, child)) = g.variants.get(&i) {\n" ++ steps .child ++
  pad ++ "} else if let Some(fields) = g.products.get(&i) {\n" ++ steps .product ++
  endCase ++ pad ++ "}\n"

private def routes (pad : String) :=
  let inner := pad ++ "    "
  pad ++ "if mode == " ++ lane .pred ++ " {\n" ++
    String.join ((plan false .earlier).map (action inner)) ++
  pad ++ "} else if mode == " ++ lane .pos ++ " {\n" ++
    casesFor inner true ++
  pad ++ "} else {\n" ++ casesFor inner false ++ pad ++ "}\n"

private def varName : Value → String
  | .joined => "joined" | .sent => "sent" | .old => "old"

private def compile (pad : String) : Command → String
  | .store v => pad ++ "table[i][mode] = " ++ varName v ++ ";\n"
  | .fanout v =>
    pad ++ "children(g, i, mode, false, |j, m| stack.push((j, m, " ++ varName v ++ ")));\n"
  | .both l r => compile pad l ++ compile pad r
  | .changed x y code =>
    pad ++ "if " ++ varName x ++ " != " ++ varName y ++ " {\n" ++
    compile (pad ++ "    ") code ++ pad ++ "}\n"

private def walk :=
  "// Sparse.implements and Region.Switch.loop_iff. This walk only preserves sets.\n" ++
  "// The callback cannot depend on which position is visited first.\n" ++
  "impl Graph {\n" ++
  "    pub(super) fn mark_interface(\n" ++
  "        &self,\n" ++
  "        roots: impl IntoIterator<Item = Id>,\n" ++
  "        mut each: impl FnMut(Id, bool),\n" ++
  "    ) {\n" ++
  "        let skip = self.product_bounds.is_empty();\n" ++
  "        let mut seen = PortSet::default();\n" ++
  "        let mut stack: smallvec::SmallVec<[(Id, usize); 8]> =\n" ++
  "            roots.into_iter().map(|i| (i, " ++ lane .pos ++ ")).collect();\n" ++
  "        const { assert!(size_of::<Port>() >= 3) }\n" ++
  "        let slots = 3 * self.ports.len();\n" ++
  "        let cutoff = slots / " ++ toString Region.Switch.ratio ++ ";\n" ++
  "        let mut dense = (stack.len() > cutoff).then(|| vec![false; slots]);\n" ++
  "        #[cfg(test)]\n" ++
  "        let mut trace = upper_probe::sparse::Trace::begin(&stack, skip, dense.as_deref());\n" ++
  "        while let Some((i, mode)) = stack.pop() {\n" ++
  "            #[cfg(test)]\n" ++
  "            if let Some(t) = &mut trace {\n" ++
  "                t.popped += 1;\n" ++
  "            }\n" ++
  "            let key = 3 * i + mode;\n" ++
  "            if let Some(table) = &mut dense {\n" ++
  "                if std::mem::replace(&mut table[key], true) {\n" ++
  "                    continue;\n" ++
  "                }\n" ++
  "            } else {\n" ++
  "                if !seen.insert(key) {\n" ++
  "                    continue;\n" ++
  "                }\n" ++
  "                if seen.len() > cutoff {\n" ++
  "                    let mut table = vec![false; slots];\n" ++
  "                    #[cfg(test)]\n" ++
  "                    if let Some(t) = &mut trace {\n" ++
  "                        t.writes += table.len();\n" ++
  "                    }\n" ++
  "                    for k in std::mem::take(&mut seen) {\n" ++
  "                        #[cfg(test)]\n" ++
  "                        if let Some(t) = &mut trace {\n" ++
  "                            t.writes += 1;\n" ++
  "                        }\n" ++
  "                        table[k] = true;\n" ++
  "                    }\n" ++
  "                    dense = Some(table);\n" ++
  "                }\n" ++
  "            }\n" ++
  "            #[cfg(test)]\n" ++
  "            if let Some(t) = &mut trace {\n" ++
  "                t.trace.push(key);\n" ++
  "            }\n" ++
  "            if mode != " ++ lane .pred ++ " {\n" ++
  "                let positive = mode == " ++ lane .pos ++ ";\n" ++
  "                #[cfg(test)]\n" ++
  "                if let Some(t) = &mut trace {\n" ++
  "                    t.sent.push((i, positive));\n" ++
  "                }\n" ++
  "                each(i, positive);\n" ++
  "            }\n" ++
  "            children(self, i, mode, skip, |j, m| stack.push((j, m)));\n" ++
  "        }\n" ++
  "        #[cfg(test)]\n" ++
  "        if let Some(t) = trace {\n" ++
  "            t.finish(self);\n" ++
  "        }\n" ++
  "    }\n" ++
  "}\n\n"

def source :=
  "// Generated by lean/RunRustExposure.lean. See Exposure.Native.move_eq.\n" ++
  "use super::*;\n\n" ++
  "#[inline]\n" ++
  "fn children(g: &Graph, i: Id, mode: usize, skip: bool, mut push: impl FnMut(Id, usize)) {\n" ++
  routes "    " ++ "}\n\n" ++ walk ++
  "// Positive and negative visits are distinct from predecessor-only searches.\n" ++
  "// Each entry can grow by at most two bits, even on a cyclic graph.\n" ++
  "pub(super) fn collect(g: &Graph, roots: &[(Id, Formatting)]) -> (Vec<Id>, Vec<Id>) {\n" ++
  "    let mut table = vec![[0u8; 3]; g.ports.len()];\n" ++
  "    for &(i, role) in roots {\n" ++
  "        table[i][" ++ lane .pos ++ "] |= match role {\n" ++
  "            Formatting::Display => " ++ sourceBit .display ++ ",\n" ++
  "            Formatting::Debug => " ++ sourceBit .debug ++ ",\n" ++
  "        };\n" ++
  "    }\n" ++
  "    let mut stack = Vec::with_capacity(roots.len());\n" ++
  "    for (i, row) in table.iter_mut().enumerate() {\n" ++
  "        let seed = std::mem::take(&mut row[" ++ lane .pos ++ "]);\n" ++
  "        if seed != 0 {\n" ++
  "            stack.push((i, " ++ lane .pos ++ ", seed));\n" ++
  "        }\n" ++
  "    }\n" ++
  "    #[cfg(test)]\n    let mut visits = 0;\n" ++
  "    while let Some((i, mode, sent)) = stack.pop() {\n" ++
  "        #[cfg(test)]\n        {\n            visits += 1;\n        }\n" ++
  "        let old = table[i][mode];\n" ++
  "        let joined = old | sent;\n" ++
  compile "        " program ++
  "    }\n" ++
  "    #[cfg(test)]\n    weak_probe::exposure(g, roots, visits, &table);\n" ++
  "    let (mut display, mut debug) = (Vec::new(), Vec::new());\n" ++
  "    for (i, [positive, negative, _]) in table.into_iter().enumerate() {\n" ++
  "        let both = positive | negative;\n" ++
  "        if both != 0 && (g.leaf(i) || g.ports[i].arrow.is_some()) {\n" ++
  "            if both & " ++ sourceBit .display ++ " != 0 {\n" ++
  "                display.push(i);\n" ++
  "            }\n" ++
  "            if both & " ++ sourceBit .debug ++ " != 0 {\n" ++
  "                debug.push(i);\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    (display, debug)\n}\n"

end Yulang.UnifiedInference.SccProjection.Exposure.Native
