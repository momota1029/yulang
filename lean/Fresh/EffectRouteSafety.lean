import Fresh.EffectRouteSolver

/-! The independent event interpreter, the inferred stack transitions,
    and the outer state and echo loops refer to the same program. -/
namespace Fresh.Effect.Route.Flow
open Payload Interval
open Twice (Outer)
variable {h : Nat} {a : Shape} {x : Script h [] a} {s : Stack h Nat} {i : Inputs}
  {o : Outer} {v : Center.Declarations} {ans : Answer a}

def Runs (raw : Code h [] a) (stack : Stack h Nat) (p : Plan [] a) :=
  ∃ eq : raw.width = p.sites, execute stack (raw.emit (relabel eq id) root Env.empty) =
    Twice.Events.lift p.execute

theorem Compiles.runs {raw : Code h [] a} {p} (ok : raw.Compiles s p) : raw.Runs s p :=
  ⟨ok.size,ok.correct id root Env.empty⟩

theorem safe (ok : x.infer s i o v = .solved ans) :
    ∃ (raw : Code h [] a) (j : Job a),
      x.build = some raw ∧ raw.Runs s j.program.core ∧ j.inputs = x.config i ∧
      i.loop.infer = some j.cell ∧ ∀ ρ, Center.Admits v ans.table ρ → o.Safe j ans v ρ := by
  obtain ⟨_,exp,outer⟩ := (x.solved ..).mp ok
  obtain ⟨j,eq,low,loop,fit⟩ := Outer.safe outer
  obtain ⟨raw,built,linked⟩ := exp.compile low
  exact ⟨raw,j,built,linked.runs,eq,loop,fit⟩

theorem result {x : Script h [] .atom} {ans : Answer .atom}
    (ok : x.infer s i o v = .solved ans) :
    ∃ (raw : Code h [] .atom) (p : Plan [] .atom) (c : Cell),
      x.build = some raw ∧ raw.Runs s p ∧ i.loop.infer = some c ∧ o.Outputs p c i ans v := by
  obtain ⟨_,exp,outer⟩ := (x.solved ..).mp ok
  obtain ⟨p,c,low,loop,fit⟩ := Outer.result outer
  obtain ⟨raw,built,linked⟩ := exp.compile low
  exact ⟨raw,p,c,built,linked.runs,loop,fit⟩

theorem center_fresh (ok : x.infer s i o v = .solved ans) {j}
    (mem : j ∈ x.locals i) : j < ans.center := by
  obtain ⟨_,_,outer⟩ := (x.solved ..).mp ok
  obtain ⟨job,inputs,m⟩ := Outer.job outer
  obtain ⟨q,_,prep,_,rfl⟩ := (job.infer_some ..).mp m
  unfold Job.prepare at prep
  split at prep
  · obtain ⟨cs,_,rfl⟩ := Option.map_eq_some_iff.mp prep
    apply StateProblem.fresh
    simp [StateProblem.names,Job.make,Cell.initialized,Cell.problem,inputs,config,mem]
  · contradiction

/-- When the whole invocation is hidden, only the new indices and the
    state center are existential. All preexisting choices are preserved. -/
theorem hide (ok : x.infer s i o v = .solved ans) (ρ : Substitution) (t : Named.Value) :
    (∃ σ, (∀ j, j ∉ x.locals i → j ≠ ans.center → σ j = ρ j) ∧
      σ ans.center = t ∧ Center.Admits v ans.table σ) ↔
    ∃ τ, (∀ j, j ∉ x.locals i → τ j = ρ j) ∧ x.Typing s i o v τ t := by
  have same (τ) : ans.Accepts v τ t ↔ x.Typing s i o v τ t := by
    rw [← principal,ok]
    simp
  simp only [← same]
  constructor
  · rintro ⟨σ,agree,e,adm⟩
    refine ⟨fun j => if j = ans.center then ρ j else σ j,?_,σ,?_,e,adm⟩
    · intro j m
      by_cases eq : j = ans.center <;> simp [eq,agree j m]
    · exact fun _ ne => (ite_eq_right ne).symm
  · rintro ⟨τ,old,σ,agree,eq,adm⟩
    exact ⟨σ,fun j m ne => (agree j ne).trans (old j m),eq,adm⟩

end Fresh.Effect.Route.Flow
