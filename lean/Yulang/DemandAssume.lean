import Yulang.DemandNeutral

/-!
# Discharging forced bounds before component splitting

The outer conjunction imposes every atom reached without a choice.
Reject a contradiction there first. Inside alternatives, atoms conflicting
with a forced bound can never hold and are replaced by false. Removing
the forced atoms then preserves existential feasibility, even when their
slots also occur in the remaining formula.
-/

namespace Yulang.Demand.Circuit

open Inference (Comp)
open SignedStructural

variable {α : Type}

private def mandatoryAcc : Circuit α → List α → List α
  | .atom a, tail => a :: tail
  | .both p q, tail => mandatoryAcc p (mandatoryAcc q tail)
  | _, tail => tail

/-- Stop at each disjunction. The accumulator avoids appending subtrees. -/
def mandatory (p : Circuit α) : List α := mandatoryAcc p []

private theorem mandatoryAcc_eq (p : Circuit α) (tail : List α) :
    mandatoryAcc p tail = p.mandatory ++ tail := by
  unfold mandatory
  induction p generalizing tail with
  | yes | no | atom | either => simp [mandatoryAcc]
  | both p q hp hq =>
    rw [mandatoryAcc, mandatoryAcc, hp, hp (mandatoryAcc q []), hq tail, List.append_assoc]

@[simp] theorem mandatory_yes : (yes : Circuit α).mandatory = [] := rfl
@[simp] theorem mandatory_no : (no : Circuit α).mandatory = [] := rfl
@[simp] theorem mandatory_atom (a : α) : (atom a).mandatory = [a] := rfl
@[simp] theorem mandatory_either (p q : Circuit α) : (either p q).mandatory = [] := rfl

@[simp] theorem mandatory_both (p q : Circuit α) :
    (both p q).mandatory = p.mandatory ++ q.mandatory := mandatoryAcc_eq p q.mandatory

private def simplify (allowed : α → Bool) : Bool → Circuit α → Circuit α
  | _, .yes => .yes
  | _, .no => .no
  | true, .atom _ => .yes
  | false, .atom a => if allowed a then .atom a else .no
  | outer, .both p q => conj (simplify allowed outer p) (simplify allowed outer q)
  | _, .either p q => disj (simplify allowed false p) (simplify allowed false q)

def residual (allowed : α → Bool) (p : Circuit α) := simplify allowed true p

private theorem simplify_iff (allowed : α → Bool) (R : α → Prop)
    (sound : ∀ a, R a → allowed a = true) (p : Circuit α) (outer : Bool) :
    p.Holds R ↔ (outer = true → ∀ a ∈ p.mandatory, R a) ∧
      (simplify allowed outer p).Holds R := by
  induction p generalizing outer with
  | yes | no => simp [simplify, Holds]
  | atom a =>
    cases outer
    · cases h : allowed a with
      | true => simp [simplify, h, Holds]
      | false =>
        have impossible : ¬ R a := fun ha => Bool.false_ne_true (h.symm.trans (sound a ha))
        simp [simplify, h, Holds, impossible]
    · simp [simplify, Holds]
  | either p q hp hq =>
    simp [simplify, disj_iff, Holds, hp false, hq false]
  | both p q hp hq =>
    cases outer
    · simp [simplify, conj_iff, Holds, hp false, hq false]
    · simp only [simplify, conj_iff, Holds, hp true, hq true, mandatory_both,
        List.forall_mem_append, forall_const]
      exact and_and_and_comm

theorem residual_iff (allowed : α → Bool) (R : α → Prop) (p : Circuit α)
    (sound : ∀ a, R a → allowed a = true) :
    p.Holds R ↔ (∀ a ∈ p.mandatory, R a) ∧ (residual allowed p).Holds R := by
  simpa only [forall_const, residual] using simplify_iff allowed R sound p true

theorem mandatory_of {R : α → Prop} {p : Circuit α} (h : p.Holds R) :
    ∀ a ∈ p.mandatory, R a :=
  ((residual_iff (fun _ => true) R p (fun _ _ => rfl)).mp h).1

private theorem conj_preserves (R : α → Prop) (p q : Circuit α)
    (hp : ∀ a ∈ p.atoms, R a) (hq : ∀ a ∈ q.atoms, R a) :
    ∀ a ∈ (conj p q).atoms, R a := by
  unfold conj
  split <;> first
    | exact hp
    | exact hq
    | rw [atoms_both, List.forall_mem_append]; exact ⟨hp, hq⟩
    | simp

private theorem disj_preserves (R : α → Prop) (p q : Circuit α)
    (hp : ∀ a ∈ p.atoms, R a) (hq : ∀ a ∈ q.atoms, R a) :
    ∀ a ∈ (disj p q).atoms, R a := by
  unfold disj
  split <;> first
    | exact hp
    | exact hq
    | rw [atoms_either, List.forall_mem_append]; exact ⟨hp, hq⟩
    | simp

private theorem simplify_allowed (allowed : α → Bool) (p : Circuit α) (outer : Bool) :
    ∀ a ∈ (simplify allowed outer p).atoms, allowed a = true := by
  induction p generalizing outer with
  | yes | no => simp [simplify]
  | atom a => cases outer <;> cases h : allowed a <;> simp [simplify, h]
  | both p q hp hq => exact conj_preserves _ _ _ (hp outer) (hq outer)
  | either p q hp hq => exact disj_preserves _ _ _ (hp false) (hq false)

theorem residual_allowed (allowed : α → Bool) (p : Circuit α) :
    ∀ a ∈ (residual allowed p).atoms, allowed a = true :=
  simplify_allowed allowed p true

private def allAtoms : List α → Circuit α
  | [] => .yes
  | a :: xs => .both (.atom a) (allAtoms xs)

private theorem allAtoms_iff (xs : List α) (R : α → Prop) :
    (allAtoms xs).Holds R ↔ ∀ a ∈ xs, R a := by
  induction xs <;> simp_all [allAtoms, Holds]

private theorem allAtoms_atoms (xs : List α) : (allAtoms xs).atoms = xs := by
  induction xs <;> simp_all [allAtoms]

variable {d : Nat} {K ι : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound ι C

/-- The residual may use a different valuation. Every surviving atom is
compatible with all mandatory atoms, which lets independence merge the
two witnesses. -/
theorem assume_iff (g : Flow ι) (p : Circuit B) (allowed : B → Bool)
    (ok : ∀ a, allowed a = true ↔ ∀ b ∈ mandatory p,
      Bound.compatible g a b = true ∧ Bound.compatible g b a = true) :
    Feasible g p ↔
      (∀ a ∈ mandatory p, allowed a = true) ∧ Feasible g (residual allowed p) := by
  have admits {v : ι → C} (flow : g.Respects v)
      (forced : ∀ a ∈ p.mandatory, Bound.Holds v a) (a : B) (ha : Bound.Holds v a) :
      allowed a = true :=
    (ok a).mpr fun b hb => ⟨Bound.compatible_of g flow ha (forced b hb),
      Bound.compatible_of g flow (forced b hb) ha⟩
  constructor
  · rintro ⟨v, flow, sat⟩
    have forced := mandatory_of sat
    have permit := admits flow forced
    exact ⟨fun a ha => permit a (forced a ha), v, flow,
      ((residual_iff allowed _ p permit).mp sat).2⟩
  · rintro ⟨consistent, rem⟩
    have fixed : Feasible g (allAtoms p.mandatory) := by
      obtain ⟨v, flow, sat⟩ := (Bound.eliminate g p.mandatory).mpr
        (fun a ha b hb => ((ok a).mp (consistent a ha) b hb).1)
      exact ⟨v, flow, (allAtoms_iff ..).mpr sat⟩
    have separate : Apart g (residual allowed p) (allAtoms p.mandatory) := by
      rw [Apart, allAtoms_atoms]
      exact fun a ha => (ok a).mp (residual_allowed allowed p a ha)
    obtain ⟨v, flow, rest, fixedSat⟩ := (independent separate).mpr ⟨rem, fixed⟩
    have forced := (allAtoms_iff ..).mp fixedSat
    exact ⟨v, flow, (residual_iff allowed _ p (admits flow forced)).mpr ⟨forced, rest⟩⟩

end Yulang.Demand.Circuit
