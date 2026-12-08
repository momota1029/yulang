import Yulang.I145FrameRenameC698

/-! Actual captured poly variables expose the quantified frame again
at each use. Source .poly and the chosen consumer's argument share no
caller-supplied solution. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FrameSemantics (fits localCode)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C698.Alloc (Below WC WF)

theorem variable_frame_at {S : List SemanticSignature} {Γ captured : List (CommonEffectRecursiveSource.Binding s)}
    {rhs : CommonEffectRecursiveSource.Expr s} {γ : Name n → Computation}
    {q : Step n} {p : Frame n} (key : Nat) (bound : Γ[key]? = some (.poly rhs captured))
    (closurePure : q.code.row = .empty)
    (body : FrameAt S captured rhs γ q p) :
    FrameAt S Γ (.var key) γ q p := by
  intro out
  constructor
  · intro v
    obtain ⟨binding,look,typed⟩ := (CommonEffectRecursiveSource.Typing.var_iff _ _ _ _).mp v
    obtain rfl := Option.some.inj (look.symm.trans bound)
    obtain ⟨src,weaken⟩ := (CommonEffectRecursiveSource.BindingTyping.poly_iff _ _ _ _).mp typed
    obtain ⟨needs,a,fit,below⟩ := (body _).mp src
    exact ⟨needs,a,fit,below.1,(by simpa [fnValue,closurePure,RowTerm.eval] using weaken)⟩
  · rintro ⟨needs,a,fit,below⟩
    have source := (body (Comp.pure Common.model out.1)).mpr
      ⟨needs,a,fit,below.1,(by simp [fnValue,closurePure,RowTerm.eval,Comp.pure]; exact Common.rowLe_refl _)⟩
    exact (CommonEffectRecursiveSource.Typing.var_iff _ _ _ _).mpr
      ⟨_,bound,(CommonEffectRecursiveSource.BindingTyping.poly_iff _ _ _ _).mpr
        ⟨source,Common.rowEmpty_le _⟩⟩

theorem fresh_variable_application {S : List SemanticSignature}
    {Γ captured : List (CommonEffectRecursiveSource.Binding s)} {rhs x : CommonEffectRecursiveSource.Expr s}
    (γ : Name n → Computation) (q arg result : Step n) (p : Frame n) (key : Nat)
    (bound : Γ[key]? = some (.poly rhs captured))
    (has : q.frame = some p) (pureCode : q.code.row = .empty)
    (safe : WF last p) (fresh : last ≤ next)
    (old : FrameAt S captured rhs (γ ∘ move first last next) q p)
    (argAt : ExactAt S Γ x γ arg)
    (ran : apply (use (.poly q first last) next).1 arg = some result) :
    ExactAt S Γ (.app (.var key) x) γ result := by
  obtain ⟨now,read⟩ := reused_frame S captured rhs γ q p has pureCode safe fresh old
  apply applied_frame_at (f := p.rename (move first last next))
    (variable_frame_at key bound rfl read) argAt
  simpa only [apply,now] using ran

theorem clone_captures_fixed (first last next : Nat) (k : Name n) (old : Below first k) :
    move first last next k = k := by
  cases k with
  | operation _ => rfl
  | parameter v =>
    cases v with
    | center _ => rfl
    | localSlot j =>
      change j < first at old
      have before : ¬ first ≤ j := Nat.not_le_of_lt old
      simp [move,before,localName]

theorem clones_by_disjoint_uses {n : Nat} (q : Step n) (first last next : Nat) (valid : first ≤ last)
    (a b : Nat) (ha : first ≤ a ∧ a < last) (hb : first ≤ b ∧ b < last) :
    let later := (use (.poly q first last) next).2
    move (n := n) first last next (localName a) ≠ move first last later (localName b) := by
  dsimp
  simp only [use,move,localName,ha.1,ha.2,hb.1,hb.2,decide_true,Bool.true_and,ite_true]
  intro eq
  have numeric := Atom.localSlot.inj (Yulang.I145.C697.Named.Slot.parameter.inj eq)
  omega

end Yulang.I145.C698.Relation
