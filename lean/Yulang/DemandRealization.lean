import Yulang.DemandInference

/-!
# Separating open queries by declarative environments

The binding language of the signed core allows arbitrary semantic
instantiation functions. A single type argument can therefore select
any entry in a finite list by its variant label. An empty slot has an
unbound variable in an empty captured context. Neither construction
requires that the binding can be written as a surface declaration.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

private def index : Ty d K → Nat
  | .variant i _ => i
  | _ => 0

private def offer : List C → Binding M Op K (Fin d)
  | [] => .poly (.var 0) []
  | x :: xs => .signature 1 fun f => (x :: xs)[index (f 0)]?.getD x

private def atIndex {α : Type} (t : Trace α) (n : Nat) : List α :=
  t.filterMap fun z => if z.1 = n then some z.2 else none

private theorem atIndex_mem {α : Type} (t : Trace α) (n : Nat) (a : α) :
    a ∈ atIndex t n ↔ (n, a) ∈ t := by
  simp [atIndex, List.mem_filterMap, Prod.exists]

private theorem finite_extent {α : Type} (t : Trace α) :
    ∃ k, ∀ z ∈ t, z.1 < k := by
  induction t with
  | nil => exact ⟨0, by simp⟩
  | cons z t ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max (z.1 + 1) k, ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _),
      fun a ha => Nat.lt_of_lt_of_le (hk a ha) (Nat.le_max_right _ _)⟩

variable [DecidableEq K] (s : Op → Signature (model d K) K)

private theorem offer_iff (xs : List C) (c : C) :
    BindingTyping M V s (offer xs) c ↔ ∃ a ∈ xs, Comp.le M a c := by
  cases xs with
  | nil => simp [offer, BindingLookup]
  | cons x xs =>
    rw [offer, BindingTyping.signature_iff]
    constructor
    · rintro ⟨f, h⟩
      refine ⟨_, ?_, h⟩
      cases hget : (x :: xs)[index (f 0)]? with
      | none => exact List.mem_cons_self
      | some a => exact List.mem_of_getElem? hget
    · rintro ⟨a, ha, h⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
      refine ⟨fun _ => Ty.variant i .top, ?_⟩
      change Comp.le M ((x :: xs)[i]?.getD x) c
      rw [hi]
      exact h

/-- The least upward environment covering a trace has a finite realization
in the existing semantic binding language. -/
theorem realize (t : Trace C) :
    ∃ Γ, ∀ n c, BindingLookup M V s Γ n c ↔ ∃ a, (n, a) ∈ t ∧ Comp.le M a c := by
  obtain ⟨k, hk⟩ := finite_extent t
  refine ⟨List.ofFn fun i : Fin k => offer (atIndex t i.val), ?_⟩
  intro n c
  by_cases h : n < k
  · simp only [BindingLookup, List.getElem?_ofFn, dite_eq_left h, Option.some.injEq,
      exists_eq_left', offer_iff, atIndex_mem]
  · have miss : ∀ a, (n, a) ∉ t := fun a ha => h (hk (n, a) ha)
    simp [BindingLookup, h, miss]

/-- Quantification over declarative contexts is sufficient for the exact
trace comparison. The matching trace can depend on the entire left trace. -/
theorem context_iff (p q : Query C) :
    (∀ Γ, Sat (BindingLookup M V s Γ) p → Sat (BindingLookup M V s Γ) q) ↔
    ∀ t, p.accept (· = t) → ∃ u, q.accept (· = u) ∧
      ∀ z ∈ u, ∃ a, (z.1, a) ∈ t ∧ Comp.le M a z.2 := by
  constructor
  · intro h t ht
    obtain ⟨Γ, exact_Γ⟩ := realize s t
    have hp : Sat (BindingLookup M V s Γ) p :=
      (p.accept_iff _).mpr ⟨t, ht, fun z hz => (exact_Γ _ _).mpr ⟨z.2, hz, .refl _, row_refl _⟩⟩
    obtain ⟨u, hu, cu⟩ := (q.accept_iff _).mp (h Γ hp)
    exact ⟨u, hu, fun z hz => (exact_Γ _ _).mp (cu z hz)⟩
  · intro h Γ hp
    obtain ⟨t, ht, ct⟩ := (p.accept_iff _).mp hp
    obtain ⟨u, hu, cu⟩ := h t ht
    refine (q.accept_iff _).mpr ⟨u, hu, ?_⟩
    intro z hz
    obtain ⟨a, ha, le⟩ := cu z hz
    exact (Typing.var_iff ..).mp (widen ((Typing.var_iff ..).mpr (ct (z.1, a) ha)) le)

end Yulang.Demand
