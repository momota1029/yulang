import Yulang.I145FreshReadbackC697

/-! Relocation transports not only the selected type but every stored
ledger entry. Sharing one outer capture therefore does not require
sharing either the value or row coordinates of local use parameters. -/
namespace Yulang.I145.C697.Emitter.Fresh

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (typeSlots rowSlots type_eval_agrees row_eval_agrees)

theorem need_evaluation (g : Need n) (ρ σ : Name n → Computation)
    (agreement : ∀ k ∈ g.names, ρ k = σ k) :
    g.Holds ρ ↔ g.Holds σ := by
  cases g with
  | val a b =>
    simp only [Need.Holds]
    rw [type_eval_agrees a ρ σ (fun k h => agreement k (List.mem_append_left _ h)),
      type_eval_agrees b ρ σ (fun k h => agreement k (List.mem_append_right _ h))]
  | eff a b =>
    simp only [Need.Holds]
    rw [row_eval_agrees a ρ σ (fun k h => agreement k (List.mem_append_left _ h)),
      row_eval_agrees b ρ σ (fun k h => agreement k (List.mem_append_right _ h))]

theorem rename_need (g : Need n) (f : Name n → Name n) (ρ : Name n → Computation) :
    (g.rename f).Holds ρ ↔ g.Holds (ρ ∘ f) := by
  cases g <;> simp [Need.Holds,Need.rename]

theorem renamed_needs (l : List (Need n)) (f : Name n → Name n) (ρ : Name n → Computation) :
    AllNeeds ρ (l.map (Need.rename f)) ↔ AllNeeds (ρ ∘ f) l := by
  simp only [AllNeeds,List.forall_mem_map,rename_need]

theorem ledger_use_independent (draft : Step n) (first last next : Nat)
    (room : last ≤ next) (well : ∀ g ∈ draft.needs, ∀ k ∈ g.names, boundedName last k)
    (cap p q : Name n → Computation) :
    let valuation := mergeTwo first last next cap p q
    let firstUse := use (.poly draft first last) next
    let secondUse := use (.poly draft first last) firstUse.2
    (AllNeeds valuation firstUse.1.needs ↔ AllNeeds (choice first last cap p) draft.needs) ∧
    (AllNeeds valuation secondUse.1.needs ↔ AllNeeds (choice first last cap q) draft.needs) := by
  intro val firstUse secondUse
  have e₁ : firstUse.1.needs = draft.needs.map (Need.rename (relocate first last next)) := rfl
  have e₂ : secondUse.1.needs =
    draft.needs.map (Need.rename (relocate first last (next+(last-first)))) := rfl
  constructor
  · rw [e₁,renamed_needs]
    exact forall_congr' (fun g => forall_congr' (fun h =>
      need_evaluation g _ _ (fun k mem => (agreement_two first last next room cap p q k (well g h k mem)).1)))
  · rw [e₂,renamed_needs]
    exact forall_congr' (fun g => forall_congr' (fun h =>
      need_evaluation g _ _ (fun k mem => (agreement_two first last next room cap p q k (well g h k mem)).2)))

end Yulang.I145.C697.Emitter.Fresh
