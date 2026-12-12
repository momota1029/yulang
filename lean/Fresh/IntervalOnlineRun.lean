import Fresh.IntervalOnlineStage

/-!
Alternate safe generalization and discovery until all sites have been
resolved or no site can advance. The number of unprocessed dots is a
strict measure. Only the final validation needs the entire cache.
-/
namespace Fresh.Interval.Scc.Online

def run (g : Group) (acc : Plan) (todo : List Dot) (a : Cache) : Option Output :=
  let p := stage g acc
  if p.closed then
    let saved := p.warm todo a
    if todo.isEmpty then ((p.publish saved).validate).map (Output.mk acc)
    else
      let r := scan (pick p todo g.registry saved) todo
      if _stuck : r.chosen = [] then none
      else run g (acc ++ r.chosen) r.pending saved
  else none
termination_by todo.length
decreasing_by exact progress _stuck

def infer (g : Group) := run g [] g.dots []

variable {g : Group} {x : Output}

theorem run_sound {acc todo a} (built : (stage g acc).Built a) (clean : Clean a todo)
    (h : run g acc todo a = some x) :
    Resolves g acc todo x.plan ∧ (stage g x.plan).infer = some x.exports := by
  rw [run] at h
  dsimp only at h
  split at h
  · rename_i closed
    have ok := (Program.closed_exact _).mp closed
    have ready := Program.warm_exact ok built clean
    split at h
    · rename_i nil
      obtain rfl := List.isEmpty_iff.mp nil
      rw [ready.finish ok] at h
      obtain ⟨out,check,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨.done ok,check⟩
    · split at h
      · contradiction
      · rename_i more
        have round := (scan_exact (ms := g.registry) ok ready todo _).mp rfl
        obtain ⟨steps,check⟩ := run_sound (round.advance ready) (round.clean ready.clean) h
        exact ⟨.step ok round more steps,check⟩
  · contradiction
termination_by todo.length
decreasing_by apply progress; assumption

theorem run_complete {acc todo a} (built : (stage g acc).Built a) (clean : Clean a todo)
    (steps : Resolves g acc todo x.plan) (check : (stage g x.plan).infer = some x.exports) :
    run g acc todo a = some x := by
  generalize eq : x.plan = final at steps
  induction steps generalizing a with
  | @done acc ok =>
    have ready := Program.warm_exact ok built clean
    rw [run]
    simp only [(Program.closed_exact _).mpr ok,↓reduceIte,List.isEmpty_nil,ready.finish ok]
    rw [← eq,check]
    rfl
  | @step acc ds r final ok round more _ ih =>
    have ready := Program.warm_exact ok built clean
    have choose := (scan_exact ok ready _ _).mpr round
    have notNil : ds.isEmpty = false := by
      cases ds with
      | nil => cases round; contradiction
      | cons => rfl
    rw [run]
    simp only [(Program.closed_exact _).mpr ok,↓reduceIte,notNil,Bool.false_eq_true,
      choose,more]
    exact ih (round.advance ready) (round.clean ready.clean) eq

theorem infer_exact (g : Group) (x : Output) :
    infer g = some x ↔
      Resolves g [] g.dots x.plan ∧ (stage g x.plan).infer = some x.exports :=
  ⟨run_sound .nil (fun _ _ h => by contradiction),
   fun ⟨steps,check⟩ => run_complete .nil (fun _ _ h => by contradiction) steps check⟩

end Fresh.Interval.Scc.Online
