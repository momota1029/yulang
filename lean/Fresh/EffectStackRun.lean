import Fresh.EffectStackExact

/-! A single public program. Fuel bounds one interaction with its
    environment, with a new bound available for every subsequent answer. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {n : Nat}

theorem run_exact (fuel) (q : Config n) :
    (run fuel q).map control = Machine.run fuel (project q) := by
  induction fuel generalizing q with
  | zero => rfl
  | succ f ih =>
    rw [run,Machine.run,← tick_exact]
    cases tick q with
    | none => rfl
    | some => exact ih _

def Models (q : Config n) (t : Run n) := Executes (project q) t

theorem compile_safe {x : Term n} {s p} (ok : compile x = some (s,p)) :
    s.OK (x.run {}) ∧ Models (start p) (x.run {}) := Machine.compile_safe ok

inductive Answer : Control n → Run n → Prop where
  | done {v} : Answer (.ret v) (.ret v)
  | request {o x rev k} : (∀ i, Models (resume {} rev i) (k i)) →
      Answer (.ask o x rev) (.ask o x k)

theorem answer_exact (c : Control n) (t) :
    Answer c t ↔ Observes (control c) t := by
  have eq (r : Segment n) (i) : project (resume {} r i) = reply (segment r) i := by
    rw [resume_exact,Deck.empty_view,List.map_nil,more_nil]
  constructor
  · intro a
    cases a with
    | done => exact .done
    | request h =>
      apply Observes.request
      intro i
      simpa only [Models,eq] using h i
  · intro obs
    cases c <;> simp only [control] at obs <;> cases obs
    · exact .done
    · rename_i h
      exact .request fun i => by rw [Models,eq]; exact h i

theorem Models.observe {q : Config n} {t} (h : Models q t) {fuel c}
    (e : run fuel q = some c) : Answer c t := by
  apply (answer_exact ..).mpr
  exact Executes.observe h (by rw [← run_exact fuel,e]; rfl)

theorem Models.finite {q : Config n} {t} (h : Models q t) :
    ∃ fuel c, run fuel q = some c ∧ Answer c t := by
  obtain ⟨fuel,c,out,obs⟩ := Executes.finite h
  rw [← run_exact] at out
  obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp out
  exact ⟨_,_,e,(answer_exact ..).mpr obs⟩

theorem pure_result {x : Term n} {s p} (ok : compile x = some (s,p)) (pure : s.row = []) :
    ∃ fuel v, run fuel (start p) = some (.ret (some v)) ∧
      x.run {} = .ret (some v) ∧ point v ∈ s.vals := by
  obtain ⟨safe,exec⟩ := compile_safe ok
  obtain ⟨v,eq,m⟩ := safe.closed pure
  rw [eq] at exec
  obtain ⟨fuel,c,out,obs⟩ := exec.finite
  cases obs
  exact ⟨_,_,out,eq,m⟩

end Fresh.Effect.Branch.Machine.Seg
