import Std

/-!
Suppliers point to consumers. Paths are finite and may revisit vertices.
The four local predicates are independent. In particular, a dispatch hit
can come from an assumption even when no exact Float seed exists.
-/
namespace Yuami.Cells

variable {V : Type} (edge : V → V → Prop)

inductive Path (s : V) : V → Prop where
  | here : Path s s
  | step {i j} : Path s i → edge i j → Path s j

def Supplied (seed : V → Prop) (t : V) : Prop :=
  ∃ s, seed s ∧ Path edge s t

variable (blocker exactFloat hit exclusion : V → Prop)

def Blocked (t : V) : Prop := Supplied edge blocker t

inductive Actual : V → Prop where
  | seed {i} : exactFloat i → ¬ Blocked edge blocker i → Actual i
  | step {i j} : Actual i → edge i j → ¬ Blocked edge blocker j → Actual j

theorem actual_iff (t : V) :
    Actual edge blocker exactFloat t ↔
      ¬ Blocked edge blocker t ∧ Supplied edge exactFloat t := by
  constructor
  · intro a
    induction a with
    | seed f ok => exact ⟨ok, _, f, .here⟩
    | step _ e ok ih =>
      obtain ⟨_, s, f, p⟩ := ih
      exact ⟨ok, s, f, .step p e⟩
  · rintro ⟨ok, s, f, p⟩
    induction p with
    | here => exact .seed f ok
    | step _ e ih =>
      apply Actual.step (ih ?_) e ok
      rintro ⟨b, bad, q⟩
      exact ok ⟨b, bad, .step q e⟩

def KeyFloat (t : V) : Prop :=
  Supplied edge hit t ∧ ¬ Supplied edge exclusion t

/-- Check the blocker summary at both endpoints. No equality or path
between the original input and its chosen center is required. -/
theorem cell_iff (input center : V) :
    (¬ Blocked edge blocker input ∧ Actual edge blocker exactFloat center ∧
      KeyFloat edge hit exclusion center) ↔
    (¬ (∃ s, blocker s ∧ (Path edge s input ∨ Path edge s center)) ∧
      Supplied edge exactFloat center ∧ Supplied edge hit center ∧
      ¬ Supplied edge exclusion center) := by
  have actual := actual_iff edge blocker exactFloat center
  constructor
  · rintro ⟨left, flow, key⟩
    obtain ⟨right, supplied⟩ := actual.mp flow
    refine ⟨?_, supplied, key⟩
    rintro ⟨s, bad, p | q⟩
    · exact left ⟨s, bad, p⟩
    · exact right ⟨s, bad, q⟩
  · rintro ⟨ok, supplied, key⟩
    refine ⟨?_, actual.mpr ⟨?_, supplied⟩, key⟩
    · rintro ⟨s, bad, p⟩
      exact ok ⟨s, bad, .inl p⟩
    · rintro ⟨s, bad, q⟩
      exact ok ⟨s, bad, .inr q⟩

#print axioms actual_iff
#print axioms cell_iff
end Yuami.Cells
