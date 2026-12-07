import Yulang.I143UnionVocabulary689

/-! The source-level strip/strip2 control. Duplicating an action under
a pure Boolean branch changes the generated constraints but not their
model set. The proof works by independent typing, not by declaring the
two constraint objects equal. -/
namespace Yulang.I143.C689.StripModels
open Yulang.I143.C687
open Common (Ty Row rowEmpty)
open CommonEffectRecursiveSource (Expr Typing SemanticSignature Binding)
open CommonEffectRequestGeneration (Computation Permission Declarations)
open Core.PresenceGeneration (Comp extend)
open C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input External Declarative raw)

theorem branch_identical {S : List SemanticSignature} {Γ : List (Binding scopes)}
    {guard action : Expr scopes} (pureGuard : Typing S Γ guard (pure (.base .bool))) (out : Computation) :
    Typing S Γ (.branch guard action action) out ↔ Typing S Γ action out := by
  constructor
  · intro both
    cases both with
    | branch condition yes no upper =>
      rename_i guardRow left right
      have side := ((Common.common_union_is_join left.1 right.1 out.1).mp upper.1).1
      exact Subsumption.typing yes ⟨side,
        fun p h => upper.2 p (Or.inr (Or.inl h))⟩
  · intro one
    refine .branch pureGuard one one ?_
    exact ⟨(Common.common_union_is_join _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩,
      fun _ h => h.elim False.elim (fun twice => twice.elim id id)⟩

theorem handler_action_congr {S : List SemanticSignature} {Γ : List (Binding scopes)}
    {a b ret op : Expr scopes} (all : ∀ c, Typing S Γ a c ↔ Typing S Γ b c)
    (permission : Permission) (operation : Nat) (out : Computation) :
    Typing S Γ (.handler permission operation a ret op) out ↔
    Typing S Γ (.handler permission operation b ret op) out := by
  rw [Typing.handler_iff,Typing.handler_iff]
  constructor
  · rintro ⟨sig,hit,allow,input,returned,works,rest⟩
    exact ⟨sig,hit,allow,input,returned,(all input).mp works,rest⟩
  · rintro ⟨sig,hit,allow,input,returned,works,rest⟩
    exact ⟨sig,hit,allow,input,returned,(all input).mpr works,rest⟩

def strip (d : Declarations Empty) (ctx : List External) (operation : Nat)
    (action : Resolved s) : Input s :=
  ⟨d,ctx,.handler .all operation action (.var 0) (.lit .bool)⟩

def strip2 (d : Declarations Empty) (ctx : List External) (operation : Nat)
    (action : Resolved s) : Input s :=
  ⟨d,ctx,.handler .all operation (.branch (.lit .bool) action action) (.var 0) (.lit .bool)⟩

theorem source_equiv (d : Declarations Empty) (ctx : List External) (operation : Nat)
    (a : Resolved s) (out : Computation) :
    Declarative (strip d ctx operation a) out ↔ Declarative (strip2 d ctx operation a) out := by
  apply handler_action_congr _ .all operation
  intro c
  exact (branch_identical (.lit (comp_refl _)) c).symm

theorem generated_equiv (d : Declarations Empty) (ctx : List External) (operation : Nat)
    (a : Resolved s) (out : Computation) :
    (raw (strip d ctx operation a)).Holds (extend Empty.elim out) ↔
     (raw (strip2 d ctx operation a)).Holds (extend Empty.elim out) := by
  rw [Yulang.I142.C677.raw_models_exact142,Yulang.I142.C677.raw_models_exact142]
  exact source_equiv d ctx operation a out

theorem resumed_residuals (d : Declarations Empty) (ctx : List External) (operation : Nat)
    (a : Resolved s) (f g : C681.EnvelopeResume.F s)
    (left : C678.resume (strip d ctx operation a) = .deferred f)
    (right : C678.resume (strip2 d ctx operation a) = .deferred g) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ g.Holds (extend Empty.elim out) :=
  (C678.resumedDeferred_exact _ _ left out).trans
    ((source_equiv d ctx operation a out).trans (C678.resumedDeferred_exact _ _ right out).symm)

end Yulang.I143.C689.StripModels
