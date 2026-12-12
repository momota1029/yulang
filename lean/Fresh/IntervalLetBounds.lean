import Fresh.IntervalLetScheme

/-!
Generalize a value by saving a finite list of the inferred nominal
intervals. No point chosen by the solver is stored. An interval may
mention both captured and private centers, even under constructors.
-/
namespace Fresh.Interval.LetPoly
open Center (Declarations)
open Refine (I)

def reject : Formula := .free [.le (.atom .int) (.atom .str)]

theorem reject_exact (d ρ) : ¬ reject.Sat d ρ := by
  simp [reject,Formula.free_exact,Center.Satisfies,Center.Meaning,Named.eval,Center.Le]

private def ids : I → List Nat
  | .hole i => [i]
  | _ => []

def centers (out : Constraints) :=
  (out.flatMap fun (a,b) => ids a ++ ids b).eraseDups

def publish (d : Declarations) (out : Constraints) : Formula :=
  ⟨(centers out).map fun i =>
    let b := Center.boundsAt d out i
    .within i b.lo b.hi⟩

private theorem absent (out : Constraints) (i : Nat) (h : i ∉ centers out) :
    (interval out i).lo = [] ∧ (interval out i).hi = [] := by
  constructor
  · cases eq : (interval out i).lo with
    | nil => rfl
    | cons x xs =>
      have m := (interval_lo out i x).mp (by simp [eq])
      exact False.elim (h (List.mem_eraseDups.mpr (List.mem_flatMap.mpr
        ⟨(x,.hole i),m,by simp [ids]⟩)))
  · cases eq : (interval out i).hi with
    | nil => rfl
    | cons x xs =>
      have m := (interval_hi out i x).mp (by simp [eq])
      exact False.elim (h (List.mem_eraseDups.mpr (List.mem_flatMap.mpr
        ⟨(.hole i,x),m,by simp [ids]⟩)))

theorem publish_exact {d cs out} (ok : Center.infer d cs = some out) (ρ) :
    Center.Satisfies d (publish d out).clauses ρ ↔ Center.Satisfies d cs ρ := by
  rw [← Center.bounds_exact ok]
  simp only [publish,Center.Satisfies,List.forall_mem_map,Center.Meaning]
  constructor
  · intro h i
    by_cases mem : i ∈ centers out
    · exact h i mem
    · obtain ⟨l,u⟩ := absent out i mem
      simp [Center.boundsAt,l,u,Center.Holds]
  · exact fun h i _ => h i

def generalize (d : Declarations) (p : Formula) : Option Formula :=
  (Center.infer d p.clauses).map (publish d)

theorem generalize_exact {d p q} (ok : generalize d p = some q) (ρ) :
    Center.Satisfies d q.clauses ρ ↔ Center.Satisfies d p.clauses ρ := by
  obtain ⟨out,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact publish_exact h ρ

theorem generalize_rejection (d p) :
    generalize d p = none ↔ ¬ ∃ ρ, Center.Satisfies d p.clauses ρ := by
  rw [← Center.infer_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]
  simp [generalize]

/-- Preserve an impossible RHS as a failed constraint, even for zero uses. -/
def save (d : Declarations) (p : Formula) := (generalize d p).getD reject

theorem save_exact (d p ρ) : (save d p).Sat d ρ ↔ p.Sat d ρ := by
  unfold save
  cases ok : generalize d p with
  | none =>
    exact ⟨fun h => False.elim (reject_exact d ρ h),
      fun ⟨_,m⟩ => False.elim ((generalize_rejection _ _).mp ok ⟨_,m⟩)⟩
  | some q => exact exists_congr fun _ => generalize_exact ok _

end Fresh.Interval.LetPoly
