import Yulang.I145BatchCallC697

namespace Yulang.I145.C697.Batch

open Yulang.I144.C690
open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Typing Expr Binding BindingTyping)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty rowLe_refl)
open Yulang.I143.C687.CapturedBoth (signatures useAST)
open Yulang.I143.C689.CapturedBatch (tuple index)
open FamilySemantics (le_trans)

def saved : Expr 1 := .lam runBody

def fitsRun (f : Computation) (binding : Binding 1) : Prop :=
  ∀ q, BindingTyping signatures binding q → TS signatures [.mono f] saved (pure q.1)

theorem saved_poly (f : Computation) : fitsRun f (.poly saved [.mono f]) :=
  fun q h => ((BindingTyping.poly_iff _ _ _ q).mp h).1

theorem saved_mono (f someType : Computation)
    (typed : TS signatures [.mono f] saved (pure someType.1)) :
    fitsRun f (.mono (pure someType.1)) := by
  intro q seen
  exact Yulang.I143.C687.Subsumption.typing typed
    ⟨((BindingTyping.mono_iff _ _ _).mp seen).1,rowLe_refl _⟩

def closure (f x domain : Computation) (b : Bool) : Computation :=
  fnValue domain (useRow f x b) rowEmpty

theorem use_lower (f : Computation) (slot : Binding 1) (okay : fitsRun f slot)
    (b : Bool) (out : Computation)
    (typed : TS signatures [slot,.mono f] (useAST (index b)).embed out) :
    ∃ (argument x : Computation), req f x ∧
      Comp.le Common.model (closure f x argument b) out := by
  have expr : (useAST (index b)).embed = .lam (.app (.var 1) (thunkExpr b)) := rfl
  rw [expr] at typed
  obtain ⟨domain,inner,application,above⟩ :=
    (Typing.lam_iff _ _ (.app (.var 1) (thunkExpr b)) _).mp typed
  obtain ⟨a,c,r,fn,thunk,result⟩ := (Typing.app_iff _ _ _ _ _).mp application
  obtain ⟨active,look,model⟩ := (Typing.var_iff _ _ 1 _).mp fn
  have eq : some slot = some active := look
  obtain rfl := Option.some.inj eq.symm
  have actually := okay (Comp.arrow Common.model a c,r) model
  obtain ⟨x,fx,rest⟩ := run_call_lower f b a c _ thunk actually
  have outRel := le_trans _ c _ rest ⟨result.1,fun p h => result.2 p (.inr h)⟩
  exact ⟨domain,x,fx,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
    ⟨comp_refl _,outRel,rowLe_refl _⟩) above⟩

theorem can_run_at (f g x y : Computation) (fx : req f x) (gy : req g y) :
    TS signatures [.mono f] saved (fnValue g (bothCall f g x y) rowEmpty) := by
  have first := (call_shape [Binding.mono g,Binding.mono f] 1 f _ rfl).mpr ⟨x,fx,comp_refl _⟩
  have second := (call_shape [Binding.mono g,Binding.mono f] 0 g _ rfl).mpr ⟨y,gy,comp_refl _⟩
  exact .lam (.pair first second (comp_refl _)) (comp_refl _)

theorem use_typed (f x domain : Computation) (b : Bool) (fx : req f x) :
    TS signatures [.poly saved [.mono f],.mono f] (useAST (index b)).embed (closure f x domain b) := by
  have value := can_run_at f (thunkVal b) x (requestVal b) fx (Common.subtype_refl _)
  have fn : TS signatures [.mono domain,.poly saved [.mono f],.mono f] (.var 1)
      (fnValue (thunkVal b) (bothCall f (thunkVal b) x (requestVal b)) rowEmpty) :=
    .var rfl (.poly value (rowLe_refl _))
  have thunk := thunk_typing [.mono domain,.poly saved [.mono f],.mono f] b
  refine .lam (.app fn thunk ?_) (comp_refl _)
  exact ⟨Common.subtype_refl _,fun p h => h.elim False.elim
    (fun h => h.imp id (fun r => r.elim False.elim id))⟩

inductive Sites : List Bool → Type
  | nil : Sites []
  | cons (domain result : Computation) : Sites bs → Sites (b :: bs)

def Ready (f : Computation) : {uses : List Bool} → Sites uses → Prop
  | _,.nil => True
  | _,.cons _ result rest => req f result ∧ Ready f rest

def resultTy (f : Computation) : {uses : List Bool} → Sites uses → Common.Ty
  | _,.nil => .base .unit
  | b::_,.cons domain value rest => Common.pair (closure f value domain b).1 (resultTy f rest)

def result (f : Computation) (code : Sites uses) : Computation :=
  pure (resultTy f code)

theorem tuple_typed_lower (f : Computation) (slot : Binding 1) (good : fitsRun f slot)
    (uses : List Bool) (out : Computation) (src : TS signatures [slot,.mono f] (tuple uses).embed out) :
    ∃ d : Sites uses, Ready f d ∧ Comp.le Common.model (result f d) out := by
  induction uses generalizing out with
  | nil => exact ⟨.nil,trivial,(Typing.lit_iff _ _ _ _).mp src⟩
  | cons b bs ih =>
    obtain ⟨a,c,ta,tc,above⟩ := (Typing.pair_iff _ _ _ _ _).mp src
    obtain ⟨dom,x,fit,fitAbove⟩ := use_lower f slot good b a ta
    obtain ⟨d,ready,bound⟩ := ih c tc
    exact ⟨.cons dom x d,⟨fit,ready⟩,le_trans _ (Common.pair a.1 c.1,Common.rowJoin a.2 c.2) _
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨fitAbove.1,bound.1⟩,Common.rowEmpty_le _⟩ above⟩

theorem tuple_can_type (f : Computation) (d : Sites uses) (ready : Ready f d) :
    TS signatures [.poly saved [.mono f],.mono f] (tuple uses).embed (result f d) := by
  induction d with
  | nil => exact .lit (comp_refl _)
  | cons a x d ih =>
    exact .pair (use_typed f x a _ ready.1) (ih ready.2)
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩

end Yulang.I145.C697.Batch
