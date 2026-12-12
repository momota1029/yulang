import Fresh.IntervalOnlineSolver
import Fresh.IntervalAmbientSize

/-! When the capture list is empty, a successful generalization already
    witnesses the component's entire ambient condition. It is sufficient
    to retain the signatures of such a group for all later requests. -/
namespace Fresh.Interval.Scc
open LetPoly (Formula)

theorem saved_witness (d q) :
    (LetPoly.generalize d q).isSome = true ↔ ∃ σ, (LetPoly.save d q).Sat d σ := by
  simp only [LetPoly.save_exact]
  have sat : (∃ ρ, Center.Satisfies d q.clauses ρ) ↔ ∃ σ, q.Sat d σ := by
    constructor
    · rintro ⟨ρ,s⟩
      exact ⟨ρ ∘ LetPoly.outer,ρ ∘ LetPoly.inner,by rw [LetPoly.unpack]; exact s⟩
    · rintro ⟨σ,τ,h⟩; exact ⟨_,h⟩
  cases h : LetPoly.generalize d q with
  | none =>
    exact iff_of_false (by decide) (fun e => (LetPoly.generalize_rejection d q).mp h (sat.mpr e))
  | some x =>
    have s : ∃ ρ, Center.Satisfies d q.clauses ρ := by
      rw [← Center.infer_exact]
      simp only [LetPoly.generalize] at h
      obtain ⟨out,ok,_⟩ := Option.map_eq_some_iff.mp h
      exact ⟨out,ok⟩
    exact iff_of_true rfl (sat.mp s)

namespace Program
variable {p : Program} {a : Cache}

/-- An occurrence of the successful computation that produced a table,
    rather than a second execution of that computation. -/
def Passed (p : Program) (a : Cache) (i : Nat) :=
  ∃ prev, p.Built prev ∧ p.Available prev i ∧
    fetch a i = some (p.frame i prev).table ∧
    (LetPoly.generalize p.variance (p.build (p.members i) prev)).isSome = true

theorem Built.isolated (b : p.Built a) (nil : p.captured = []) (ρ) :
    (p.required a).Sat p.variance ρ ↔ ∀ i ∈ p.representatives a, p.Passed a i := by
  simp only [required,conjoin_exact,List.forall_mem_map]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  constructor
  · intro sat
    unfold ambient at sat
    cases hit : fetch a i with
    | none =>
      rw [hit] at sat
      exact False.elim (LetPoly.reject_exact _ _ sat)
    | some q =>
      obtain ⟨old,built,ready,rfl⟩ := b.origin hit
      rw [hit] at sat
      obtain ⟨σ,_,h⟩ := (restrict_exact _ _ _ _).mp sat
      exact ⟨old,built,ready,hit,(saved_witness _ _).mpr ⟨σ,h⟩⟩
  · rintro ⟨old,_,_,hit,pass⟩
    obtain ⟨σ,sat⟩ := (saved_witness _ _).mp pass
    unfold ambient
    rw [hit]
    exact (restrict_exact _ _ _ _).mpr ⟨σ,by simp [nil],sat⟩

theorem valid_all (v : p.Valid σ) (nil : p.captured = []) (ρ) : p.Valid ρ := by
  refine ⟨v.1,?_⟩
  intro i dec
  obtain ⟨t,h⟩ := v.2 i dec
  exact ⟨t,(captured_eq (by simp [nil])).mp h⟩

end Program

namespace Online
variable {g : Group} {x : Output}

/-- Only an already validated group may use this projection. -/
def reuse (g : Group) (x : Output) : Exports :=
  if g.captured.isEmpty then {x.exports with required := .free []} else x.exports

theorem reuse_query (ok : infer g = some x) (qs ρ) :
    ((reuse g x).query qs).Sat (reuse g x).variance ρ ↔ Meets g qs ρ := by
  rw [← query_exact ok]
  unfold reuse
  split
  · rename_i nil
    obtain ⟨_,run⟩ := (infer_exact _ _).mp ok
    obtain ⟨⟨σ,v⟩,eq⟩ := (Program.infer_exact _ _).mp run
    have all := Program.valid_all v (List.isEmpty_iff.mp nil) ρ
    have req : x.exports.required.Sat x.exports.variance ρ := by
      rw [eq]
      exact (Program.required_exact v.1 ρ).mpr all
    simp only [Exports.query,Formula.both_exact,req,true_and,Formula.free_exact]
    simp [Center.Satisfies]
  · rfl

theorem reuse_solve_exact (ok : infer g = some x) (qs) :
    (∃ ρ, (reuse g x).solve qs = some ρ) ↔ ∃ ρ, Meets g qs ρ := by
  rw [Exports.solve_exact]
  exact exists_congr fun _ => reuse_query ok _ _

theorem reuse_sound (ok : infer g = some x) {qs ρ} (hit : (reuse g x).solve qs = some ρ) :
    Meets g qs ρ := (reuse_query ok _ _).mp (Exports.sound hit)

end Online
end Fresh.Interval.Scc
