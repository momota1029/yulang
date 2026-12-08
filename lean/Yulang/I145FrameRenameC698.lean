import Yulang.I145UnknownCallC698

/-! Relabel live abstractions together with their residual ledger. Local
argument substitution cannot collide with a capture or a different
original local: the numeric relocation is injective on the old cutoff,
not necessarily on all natural numbers. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FrameSemantics (fits localCode)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C698.Alloc (Below WC WF)
open Yulang.I145.C696.Readback (code_eval_agrees)

theorem need_eval_rename (f : Name n → Name n) (γ : Name n → Computation) (g : Need n) :
    (g.rename f).Holds γ ↔ g.Holds (γ ∘ f) := by
  cases g <;> simp [Need.rename,Need.Holds,TyTerm.eval_rename,RowTerm.eval_rename]

theorem needs_eval_rename (f : Name n → Name n) (γ : Name n → Computation) (goals : List (Need n)) :
    AllNeeds γ (goals.map (Need.rename f)) ↔ AllNeeds (γ ∘ f) goals := by
  simp only [AllNeeds,List.forall_mem_map,need_eval_rename]

theorem frame_fits_rename (f : Name n → Name n) (γ : Name n → Computation) (p : Frame n)
    (a : Computation) :
    fits (p.rename f) γ a ↔ fits p (γ ∘ f) a := by
  simp [fits,Frame.rename,TyTerm.eval_rename]

theorem generalized_changed_rename (f : Name n → Name n) (γ : Name n → Computation)
    (k j : Name n) (a : Computation)
    (preserve : f j = f k → j = k) :
    changed γ (f k) a (f j) = changed (γ ∘ f) k a j := by
  by_cases h : j = k
  · subst j
    simp
  · have notSame : f j ≠ f k := fun i => h (preserve i)
    simp [changed,h,notSame]

theorem frame_body_rename (f : Name n → Name n) (γ : Name n → Computation) (p : Frame n)
    (cut : Nat) (safe : WF cut p)
    (inj : ∀ j k, Below cut j → Below cut k → f j = f k → j = k) (a : Computation) :
    localCode (p.rename f) γ a = localCode p (γ ∘ f) a := by
  unfold localCode Frame.rename
  rw [CompTerm.eval_rename]
  exact code_eval_agrees p.body _ _ fun j uses => generalized_changed_rename f γ _ j a
      (inj j p.argName ((List.mem_append.mp uses).elim (safe.2.2.1 j) (safe.2.2.2 j)) safe.1)

theorem move_injective_below (first last next : Nat) (fresh : last ≤ next)
    (j k : Name n) (bj : Below last j) (bk : Below last k) :
    move first last next j = move first last next k → j = k := by
  cases j <;> cases k <;> try {intro h; cases h; rfl}
  case parameter.parameter j k =>
    cases j <;> cases k <;> try {intro h; cases h; rfl}
    case localSlot.localSlot a b =>
      change a < last at bj
      change b < last at bk
      simp only [move,decide_eq_true_eq,Bool.and_eq_true,localName,
        Yulang.I145.C697.Named.Slot.parameter.injEq,Atom.localSlot.injEq]
      by_cases ea : first ≤ a
      · by_cases eb : first ≤ b
        · simp only [ea,eb,bj,bk,and_self,ite_true]
          intro eq; have numeric := Atom.localSlot.inj (Yulang.I145.C697.Named.Slot.parameter.inj eq); omega
        · simp only [ea,eb,bj,and_self,false_and,ite_true,ite_false]
          intro eq; have numeric := Atom.localSlot.inj (Yulang.I145.C697.Named.Slot.parameter.inj eq); omega
      · by_cases eb : first ≤ b
        · simp only [ea,eb,bk,and_self,false_and,ite_true,ite_false]
          intro eq; have numeric := Atom.localSlot.inj (Yulang.I145.C697.Named.Slot.parameter.inj eq); omega
        · simp [ea,eb]
    all_goals
      simp only [move,localName]
      split <;> intro h <;> cases h
  all_goals
    cases ‹Atom n› <;> simp only [move,localName] <;> first
      | intro h; cases h
      | split <;> intro h <;> cases h

theorem framed_readback_renames {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {expr : CommonEffectRecursiveSource.Expr s} {q : Step n} {p : Frame n}
    (γ : Name n → Computation) (f : Name n → Name n) (cut : Nat)
    (safe : WF cut p) (inj : ∀ j k, Below cut j → Below cut k → f j = f k → j = k)
    (old : FrameAt S Γ expr (γ ∘ f) q p) :
    FrameAt S Γ expr γ (q.rename f) (p.rename f) := by
  intro out
  rw [old]
  change _ ↔ AllNeeds γ (q.needs.map (Need.rename f)) ∧
    ∃ a, fits (p.rename f) γ a ∧ Comp.le Common.model
      (fnValue a (localCode (p.rename f) γ a) ((q.code.row.rename f).eval Common.model γ)) out
  rw [needs_eval_rename,RowTerm.eval_rename]
  exact and_congr Iff.rfl (exists_congr (fun a => and_congr (frame_fits_rename _ _ _ _).symm
    (by rw [frame_body_rename f γ p cut safe inj])))

theorem reused_frame (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s))
    (rhs : CommonEffectRecursiveSource.Expr s) (γ : Name n → Computation) (q : Step n) (p : Frame n)
    (has : q.frame = some p) (pureCode : q.code.row = .empty) (safe : WF last p) (fresh : last ≤ next)
    (old : FrameAt S Γ rhs (γ ∘ move first last next) q p) :
    let new := (use (.poly q first last) next).1
    new.frame = some (p.rename (move first last next)) ∧
    FrameAt S Γ rhs γ new (p.rename (move first last next)) := by
  have se := framed_readback_renames γ (move first last next) last safe
    (move_injective_below first last next fresh) old
  have equal : (q.rename (move first last next)).purify = q.rename (move first last next) := by
    cases q with
    | mk code goals frame =>
      cases code with
      | mk t row =>
        change row = .empty at pureCode
        subst row
        rfl
  change ((q.rename (move first last next)).purify).frame = _ ∧
    FrameAt S Γ rhs γ (q.rename (move first last next)).purify _
  rw [equal]
  exact ⟨by simp [Step.rename,has],se⟩

end Yulang.I145.C698.Relation
