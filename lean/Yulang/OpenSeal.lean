import Yulang.OpenEdge

/-!
# Necessary flat bounds from open guards

Keep a variable at an endpoint. Inside a producer, replace a value
variable with bottom. Inside a demand, use top. Arrow inputs reverse
this choice and row terms are kept unchanged. The resulting job is a
necessary condition. The original guard still has to be checked.

Check each record spine once at its outer field. A verified tail
inherits that knowledge, while field values start separate checks.
For an unknown spine retain a closed term or use the trivial bound.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural
open ValueBoundElimination (recordSpine record_cons_mono)

variable {m d : Nat} {K : Type}
local notation "T" => TyTerm (Fin m)
local notation "V" => Fin m → Comp (model d K)

private def limit (lower : Bool) : T := if lower then .bottom else .top

private def approx (lower spine : Bool) : T → T
  | .var _ => limit lower
  | .pair x y => .pair (approx lower false x) (approx lower false y)
  | .variant i x => .variant i (approx lower false x)
  | .union x y => .union (approx lower false x) (approx lower false y)
  | .inter x y => .inter (approx lower false x) (approx lower false y)
  | .arrow x u y v => .arrow (approx (!lower) false x) u (approx lower false y) v
  | t@(.record i x y) =>
    if spine || recordSpine y then .record i (approx lower false x) (approx lower true y)
    else if closed t then t else limit lower
  | t => t

def sealTerm (lower : Bool) : T → T
  | .var i => .var i
  | x => approx lower false x

private theorem approx_closed (lower spine : Bool) (x : T) :
    closed (approx lower spine x) = true := by
  induction x generalizing lower spine with
  | var => cases lower <;> rfl
  | pair _ _ l r | union _ _ l r | inter _ _ l r | arrow _ _ _ _ l r =>
    exact Bool.and_eq_true_iff.mpr ⟨l _ _, r _ _⟩
  | variant _ _ ih => exact ih _ _
  | record i x y l r =>
    rw [approx]
    split
    · exact Bool.and_eq_true_iff.mpr ⟨l _ _, r _ _⟩
    · split
      · assumption
      · cases lower <;> rfl
  | _ => rfl

theorem sealTerm_endpoint (lower : Bool) (x : T) : endpoint (sealTerm lower x) = true := by
  unfold sealTerm
  split
  · rfl
  · have closed_approx := approx_closed lower false x
    unfold endpoint
    split
    · rfl
    · exact closed_approx

private theorem record_shapes (ρ : V) (lower : Bool) {x : T} (h : recordSpine x = true) :
    StructuralBase.IsRecord (value ρ x) ∧
    StructuralBase.IsRecord (value ρ (approx lower true x)) := by
  induction x with
  | emptyRecord => exact ⟨.empty, .empty⟩
  | record _ _ _ _ ih =>
    obtain ⟨old, new⟩ := ih h
    exact ⟨.field old, .field new⟩
  | _ => cases h

private theorem row_trans {a b c : Directed.Row d K} (h : RowLe a b) (k : RowLe b c) :
    RowLe a c := fun o mem => k _ (h o mem)

private theorem approx_sound (ρ : V) (lower spine : Bool) (x : T)
    (ok : spine = true → recordSpine x = true) :
    if lower then Subtype (value ρ (approx lower spine x)) (value ρ x)
    else Subtype (value ρ x) (value ρ (approx lower spine x)) := by
  induction x generalizing lower spine with
  | var =>
    cases lower with
    | true => exact .bottom _
    | false => exact .top _
  | pair _ _ l r =>
    cases lower with
    | true => exact .pair (l true false nofun) (r true false nofun)
    | false => exact .pair (l false false nofun) (r false false nofun)
  | variant _ _ ih =>
    cases lower with
    | true => exact .variant (ih true false nofun)
    | false => exact .variant (ih false false nofun)
  | union _ _ l r =>
    cases lower with
    | true => exact StructuralBase.union_mono (l true false nofun) (r true false nofun)
    | false => exact StructuralBase.union_mono (l false false nofun) (r false false nofun)
  | inter _ _ l r =>
    cases lower with
    | true => exact StructuralBase.inter_mono (l true false nofun) (r true false nofun)
    | false => exact StructuralBase.inter_mono (l false false nofun) (r false false nofun)
  | arrow _ _ _ _ l r =>
    cases lower with
    | true => exact .arrow (l false false nofun) (row_refl _) (r true false nofun) (row_refl _)
    | false => exact .arrow (l true false nofun) (row_refl _) (r false false nofun) (row_refl _)
  | record i x y l r =>
    by_cases tested : (spine || recordSpine y) = true
    · rw [approx, ite_eq_left tested]
      have tail : recordSpine y = true := (Bool.or_eq_true_iff.mp tested).elim ok id
      obtain ⟨old, new⟩ := record_shapes ρ lower tail
      cases lower with
      | true =>
        exact record_cons_mono (leRow := @RowLe d K) row_trans i new old
          (l true false nofun) (r true true (fun _ => tail))
      | false =>
        exact record_cons_mono (leRow := @RowLe d K) row_trans i old new
          (l false false nofun) (r false true (fun _ => tail))
    · rw [approx, ite_eq_right tested]
      by_cases c : closed (.record i x y) = true
      · rw [ite_eq_left c]
        cases lower <;> exact .refl _
      · rw [ite_eq_right c]
        cases lower with
        | true => exact .bottom _
        | false => exact .top _
  | _ => cases lower <;> exact .refl _

theorem sealTerm_sound (ρ : V) (lower : Bool) (x : T) :
    if lower then Subtype (value ρ (sealTerm lower x)) (value ρ x)
    else Subtype (value ρ x) (value ρ (sealTerm lower x)) := by
  have h := approx_sound ρ lower false x nofun
  cases x with
  | var => cases lower <;> exact .refl _
  | _ => exact h

def Job.seal (j : Job m) : Job m := ⟨j.left.map (sealTerm true), j.right.map (sealTerm false)⟩

theorem Job.seal_flat (j : Job m) : j.seal.flat = true := by
  simp only [flat, Job.seal, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map]
  exact ⟨fun x _ => sealTerm_endpoint true x, fun y _ => sealTerm_endpoint false y⟩

theorem Job.seal_width (j : Job m) : j.seal.width = j.width := by
  simp [Job.seal, width]

theorem Job.seal_sound (ρ : V) (j : Job m) (sat : j.holds ρ) : j.seal.holds ρ := by
  simp only [Job.holds, Cross, Job.seal, List.forall_mem_map]
  intro a ha b hb
  exact .trans (sealTerm_sound ρ true a) (.trans (sat a ha b hb) (sealTerm_sound ρ false b))

end Yulang.OpenGraph
