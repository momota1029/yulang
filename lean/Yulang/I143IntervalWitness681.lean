import Yulang.I143SharedSandwich680

/-! Exact counterexample search for explicit correlated intervals.
This does not search predetermined concrete instantiations and does
not decompose an arbitrary target type into such an interval. -/
namespace Yulang.I143.C681.IntervalWitness

open Common (Ty Subtype)
open C680.SharedSandwich (Observation admissible join join_exact)
open CommonEffectTypeNormalisation (subtype_top inter_upper_iff)

def meet : List Ty → Ty
  | [] => .top
  | t :: ts => .inter t (meet ts)

theorem meet_exact (ts : List Ty) (x : Ty) :
    Subtype x (meet ts) ↔ ∀ t ∈ ts, Subtype x t := by
  induction ts with
  | nil => simp [meet,subtype_top]
  | cons t ts ih =>
    exact (inter_upper_iff _ _ _).trans ((and_congr Iff.rfl ih).trans
      (by simp only [List.mem_cons,or_imp,forall_and,forall_eq]))

def lo (ps : List Observation) : Ty := join (ps.map Observation.lower)
def hi (ps : List Observation) : Ty := meet (ps.map Observation.upper)
def models (ps : List Observation) (x : Ty) : Prop := ∀ p ∈ ps, p.holds x

theorem exact (ps : List Observation) (x : Ty) :
    models ps x ↔ (∀ p ∈ ps, p.rows) ∧ Subtype (lo ps) x ∧ Subtype x (hi ps) := by
  unfold lo hi
  rw [join_exact,meet_exact]
  simp only [List.forall_mem_map]
  constructor
  · intro yes
    refine ⟨fun p m => ((p.exact x).mp (yes p m)).2.2,
      fun p m => ((p.exact x).mp (yes p m)).1,
      fun p m => ((p.exact x).mp (yes p m)).2.1⟩
  · rintro ⟨row,lower,upper⟩ p mem
    exact (p.exact x).mpr ⟨lower p mem,upper p mem,row p mem⟩

theorem admissible_iff (ps : List Observation) :
    admissible ps ↔ (∀ p ∈ ps, p.rows) ∧ Subtype (lo ps) (hi ps) := by
  unfold admissible lo hi
  rw [join_exact]
  simp only [List.forall_mem_map,meet_exact]

theorem endpoints (ps : List Observation) (okay : admissible ps) :
    models ps (lo ps) ∧ models ps (hi ps) := by
  obtain ⟨rows,bound⟩ := (admissible_iff ps).mp okay
  exact ⟨(exact ps _).mpr ⟨rows,Common.subtype_refl _,bound⟩,
    (exact ps _).mpr ⟨rows,bound,Common.subtype_refl _⟩⟩

theorem implies_iff (ps qs : List Observation) :
    (∀ x, models ps x → models qs x) ↔
      (admissible ps → models qs (lo ps) ∧ models qs (hi ps)) := by
  constructor
  · intro h okay
    have both := endpoints ps okay
    exact ⟨h _ both.1,h _ both.2⟩
  · intro cert x positive
    obtain ⟨_,loX,xHi⟩ := (exact ps x).mp positive
    have okay := (C680.SharedSandwich.all_exact ps).mp ⟨x,positive⟩
    have ends := cert okay
    intro q mq
    obtain ⟨l,_,rows⟩ := (q.exact _).mp (ends.1 q mq)
    have u := ((q.exact _).mp (ends.2 q mq)).2.1
    exact (q.exact x).mpr
      ⟨Common.subtype_trans l loX,Common.subtype_trans xHi u,rows⟩

theorem implies_one (ps : List Observation) (q : Observation) :
    (∀ x, models ps x → q.holds x) ↔
      (admissible ps → Subtype q.lower (lo ps) ∧ Subtype (hi ps) q.upper ∧ q.rows) := by
  have asList (x : Ty) : models [q] x ↔ q.holds x := by
    change (∀ p ∈ [q], p.holds x) ↔ _
    simp
  constructor
  · intro all okay
    have both := endpoints ps okay
    have l := (q.exact _).mp (all _ both.1)
    have u := (q.exact _).mp (all _ both.2)
    exact ⟨l.1,u.2.1,l.2.2⟩
  · intro cert
    have all := (implies_iff ps [q]).mpr (fun okay => by
      obtain ⟨lower,upper,rows⟩ := cert okay
      have bounds := (admissible_iff ps).mp okay |>.2
      exact ⟨(asList _).mpr ((q.exact _).mpr ⟨lower,Common.subtype_trans bounds upper,rows⟩),
        (asList _).mpr ((q.exact _).mpr ⟨Common.subtype_trans lower bounds,upper,rows⟩)⟩)
    exact fun x hx => (asList _).mp (all x hx)

theorem failure_at_endpoint (ps : List Observation) (q : Observation) :
    (∃ x, models ps x ∧ ¬ q.holds x) ↔
      admissible ps ∧ (¬ q.holds (lo ps) ∨ ¬ q.holds (hi ps)) := by
  classical
  constructor
  · rintro ⟨x,good,bad⟩
    refine ⟨(C680.SharedSandwich.all_exact ps).mp ⟨x,good⟩,?_⟩
    by_cases l : q.holds (lo ps)
    · by_cases h : q.holds (hi ps)
      · obtain ⟨_,lx,xh⟩ := (exact ps x).mp good
        obtain ⟨ql,_,rows⟩ := (q.exact _).mp l
        have qu := ((q.exact _).mp h).2.1
        exact False.elim (bad ((q.exact _).mpr ⟨Common.subtype_trans ql lx,Common.subtype_trans xh qu,rows⟩))
      · exact Or.inr h
    · exact Or.inl l
  · rintro ⟨okay,failLow | failHigh⟩
    · exact ⟨lo ps,(endpoints ps okay).1,failLow⟩
    · exact ⟨hi ps,(endpoints ps okay).2,failHigh⟩

/-- All inequalities here are negative lower tests. Their simultaneous
failure can be checked at the same endpoint, not at separate witnesses. -/
theorem excluded_lowers (ps : List Observation) (lowerTests : List Ty) :
    (∃ x, models ps x ∧ ∀ l ∈ lowerTests, ¬ Subtype l x) ↔
      admissible ps ∧ ∀ l ∈ lowerTests, ¬ Subtype l (lo ps) := by
  constructor
  · rintro ⟨x,good,bad⟩
    exact ⟨(C680.SharedSandwich.all_exact ps).mp ⟨x,good⟩,fun l lm h =>
      bad l lm (Common.subtype_trans h ((exact ps x).mp good).2.1)⟩
  · rintro ⟨okay,bad⟩
    exact ⟨lo ps,(endpoints ps okay).1,bad⟩

/-- Dual uniform-direction rule. It does not entail a two-endpoint
decision for simultaneous lower and upper failures. -/
theorem excluded_uppers (ps : List Observation) (upperTests : List Ty) :
    (∃ x, models ps x ∧ ∀ u ∈ upperTests, ¬ Subtype x u) ↔
      admissible ps ∧ ∀ u ∈ upperTests, ¬ Subtype (hi ps) u := by
  constructor
  · rintro ⟨x,good,bad⟩
    exact ⟨(C680.SharedSandwich.all_exact ps).mp ⟨x,good⟩,fun u um h =>
      bad u um (Common.subtype_trans ((exact ps x).mp good).2.2 h)⟩
  · rintro ⟨okay,bad⟩
    exact ⟨hi ps,(endpoints ps okay).2,bad⟩

end Yulang.I143.C681.IntervalWitness
