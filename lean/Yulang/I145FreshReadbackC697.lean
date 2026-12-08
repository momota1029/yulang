import Yulang.I145RestrictedHandlerRowsC697

/-! Explicit transport through the allocator used by the actual saved
template reader. Two consecutive uses may choose independently for
every local, but late instantiation cannot rewrite the captured interval,
declaration heads, or family centres. -/
namespace Yulang.I145.C697.Emitter.Fresh

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)

def relocate (first last next : Nat) : Name n → Name n :=
  move first last next

def atUse {n : Nat} (start transfer j : Nat) : Name n :=
  localName (transfer + (j - start))

def choice (first last : Nat) (capture actual : Name n → Computation) :
    Name n → Computation
  | .parameter (.localSlot j) =>
    if first ≤ j && j < last then actual (localName j) else capture (localName j)
  | other => capture other

def mergeTwo (first last next : Nat) (cap firstUse secondUse : Name n → Computation) :
    Name n → Computation
  | .parameter (.localSlot k) =>
    if next ≤ k ∧ k < next+(last-first) then firstUse (localName (first+(k-next)))
    else if next+(last-first) ≤ k ∧ k < next+2*(last-first) then
      secondUse (localName (first+(k-(next+(last-first)))))
    else cap (localName k)
  | other => cap other

theorem first_private {n : Nat} (first last next j : Nat) (lo : first ≤ j) (hi : j < last)
    (cap p q : Name n → Computation) :
    mergeTwo first last next cap p q (relocate first last next (localName j)) = p (localName j) := by
  have h : (first ≤ j && j < last) = true := by simp [lo,hi]
  change mergeTwo first last next cap p q (if first ≤ j && j < last then _ else _) = _
  simp only [h,ite_true]
  unfold mergeTwo
  have inside : next ≤ next+(j-first) ∧ next+(j-first) < next+(last-first) := by omega
  simp only [localName,ite_eq_left inside]
  have equal : first+(next+(j-first)-next) = j := by omega
  rw [equal]

theorem second_private {n : Nat} (first last next j : Nat) (lo : first ≤ j) (hi : j < last)
    (cap p q : Name n → Computation) :
    mergeTwo first last next cap p q (relocate first last (next+(last-first)) (localName j)) =
      q (localName j) := by
  have h : (first ≤ j && j < last) = true := by simp [lo,hi]
  change mergeTwo first last next cap p q (if first ≤ j && j < last then _ else _) = _
  simp only [h,ite_true]
  unfold mergeTwo
  have no : ¬(next ≤ next+(last-first)+(j-first) ∧ next+(last-first)+(j-first) < next+(last-first)) := by omega
  have inside : next+(last-first) ≤ next+(last-first)+(j-first) ∧
      next+(last-first)+(j-first) < next+2*(last-first) := by omega
  simp only [localName,ite_eq_right no,ite_eq_left inside]
  have equal : first+(next+(last-first)+(j-first)-(next+(last-first))) = j := by omega
  rw [equal]

def boundedName (last : Nat) : Name n → Prop
  | .parameter (.localSlot j) => j < last
  | _ => True

theorem agreement_two {n : Nat} (first last next : Nat) (orbit : last ≤ next)
    (cap p q : Name n → Computation)
    (x : Name n) (valid : boundedName last x) :
    mergeTwo first last next cap p q (relocate first last next x) = choice first last cap p x ∧
    mergeTwo first last next cap p q (relocate first last (next+(last-first)) x) = choice first last cap q x := by
  cases x with
  | operation key => exact ⟨rfl,rfl⟩
  | parameter a =>
    cases a with
    | center c => exact ⟨rfl,rfl⟩
    | localSlot j =>
      change j < last at valid
      by_cases lo : first ≤ j
      · have firstHit := first_private first last next j lo valid cap p q
        have secondHit := second_private first last next j lo valid cap p q
        exact ⟨firstHit.trans (by simp [choice,lo,valid,localName]),secondHit.trans (by simp [choice,lo,valid,localName])⟩
      · have l : ¬ next ≤ j := by omega
        have r : ¬ next+(last-first) ≤ j := by omega
        constructor <;> simp [mergeTwo,relocate,move,choice,lo,localName,l,r]

theorem actual_use_val {n : Nat} (draft : Step n) (first last next : Nat)
    (room : last ≤ next) (well : ∀ x ∈ codeSlots draft.code, boundedName last x)
    (cap p q : Name n → Computation) :
    let valuation := mergeTwo first last next cap p q
    let used₁ := use (.poly draft first last) next
    let used₂ := use (.poly draft first last) used₁.2
    (used₁.1.code.eval Common.model valuation =
      (CompTerm.pure draft.code.ty).eval Common.model (choice first last cap p)) ∧
    (used₂.1.code.eval Common.model valuation =
      (CompTerm.pure draft.code.ty).eval Common.model (choice first last cap q)) := by
  intro val fst snd
  have v₁ : fst.1.code = (CompTerm.pure draft.code.ty).rename (relocate first last next) := rfl
  have v₂ : snd.1.code = (CompTerm.pure draft.code.ty).rename
    (relocate first last (next+(last-first))) := rfl
  have preserved : ∀ x ∈ codeSlots (CompTerm.pure draft.code.ty), boundedName last x := by
    intro a seen
    apply well
    exact List.mem_append_left _ (by simpa [codeSlots,CompTerm.pure,Yulang.I145.C696.Readback.rowSlots] using seen)
  constructor
  · rw [v₁,CompTerm.eval_rename]
    exact code_eval_agrees _ _ _ (fun a h => (agreement_two first last next room cap p q a
      (preserved a h)).1)
  · rw [v₂,CompTerm.eval_rename]
    exact code_eval_agrees _ _ _ (fun a h => (agreement_two first last next room cap p q a
      (preserved a h)).2)

end Yulang.I145.C697.Emitter.Fresh
