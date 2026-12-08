import Yulang.I145PurePolyControlsC697
import Yulang.I144CapturedActualC691

/-! Application at Unit in the existing shared-capture batch; combine
the result demand with the actual immediate row of the captured thunk.
No constraint from one site is resolved by selecting a row for another. -/
namespace Yulang.I145.C697.Batch

open CommonEffectRecursiveSource (Typing Expr Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I145.C697.Arrow
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty rowJoin rowLe_refl rowEmpty_le)
open Yulang.I143.C687.CapturedBoth (signatures declaration)
open Yulang.I143.C689.CapturedBatch (index key lookup)

abbrev TS := @Typing 1
def unit : Computation := pure (.base .unit)

def req (f x : Computation) : Prop :=
  Common.Subtype f.1 (Comp.arrow Common.model unit x)

def call (f x : Computation) : Computation := evalRows f.2 x

theorem call_shape (Γ : List (Binding 1)) (j : Nat) (f : Computation) (out : Computation)
    (entry : Γ[j]? = some (.mono f)) :
    TS signatures Γ (.app (.var j) (.lit .unit)) out ↔
      ∃ x, req f x ∧ Comp.le Common.model (call f x) out := by
  constructor
  · intro app
    obtain ⟨a,b,r,funT,arg,bound⟩ := (Typing.app_iff _ _ _ _ _).mp app
    have ff := (mono_var entry).mp funT
    have xx := (Typing.lit_iff _ _ _ _).mp arg
    obtain ⟨result,er,applied,after⟩ :=
      (constrain_to_argument f unit out).mp ⟨a,b,r,ff,xx,bound⟩
    exact ⟨result,applied.1,le_trans _ _ _ (rows_mono applied.2 (comp_refl _)) after⟩
  · rintro ⟨x,need,outBound⟩
    exact .app (a := unit) (b := x) (ef := f.2)
      ((mono_var entry).mpr ⟨need,rowLe_refl _⟩) (.lit (comp_refl _)) outBound

def pureRequest (choice : Bool) : Expr 1 := .request (index choice) (.lit .unit)
def thunkExpr (choice : Bool) : Expr 1 := .lam (pureRequest choice)
def effect (b : Bool) : Common.Row :=
  (CommonSignedRows.commonAlgebra 1).head (key b)
def requestVal (b : Bool) : Computation := (.base .unit,effect b)
def thunkVal (b : Bool) : Computation := fnValue unit (requestVal b) rowEmpty

theorem request_min (Γ : List (Binding 1)) (b : Bool) (out : Computation) :
    TS signatures Γ (pureRequest b) out ↔ Comp.le Common.model (requestVal b) out := by
  constructor
  · intro h
    cases h with
    | request found arg below rows =>
      obtain rfl := Option.some.inj (found.symm.trans (lookup b))
      exact ⟨below,fun p h => rows p (.inr (.inl h))⟩
  · intro h
    exact .request (signature := Yulang.I143.C687.CapturedBoth.sig (key b))
      (locals := fun _ => .base .unit) (payloadRow := rowEmpty) (lookup b) (.lit (comp_refl _))
      h.1 (fun p seen => seen.elim False.elim (fun inside => inside.elim (h.2 p) False.elim))

theorem thunk_typing (Γ : List (Binding 1)) (b : Bool) :
    TS signatures Γ (thunkExpr b) (thunkVal b) :=
  .lam ((request_min _ b _).mpr (comp_refl _)) (comp_refl _)

theorem thunk_output_floor (Γ : List (Binding 1)) (b : Bool) (f x : Computation)
    (typed : TS signatures Γ (thunkExpr b) f) (applied : req f x) :
    Comp.le Common.model (requestVal b) x := by
  obtain ⟨a,c,t,wide⟩ := (Typing.lam_iff _ _ _ _).mp typed
  have coerced : Comp.le Common.model f (fnValue unit x f.2) := ⟨applied,rowLe_refl _⟩
  have run := (arrow_le a c unit x _ _).mp (le_trans _ _ _ wide coerced)
  exact le_trans _ _ _ ((request_min _ b c).mp t) run.2.1

def runBody : Expr 1 :=
  .pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit))

def bothCall (f g x y : Computation) : Computation :=
  (Common.pair x.1 y.1,rowJoin (call f x).2 (call g y).2)

theorem run_body (Γ : List (Binding 1)) (f g : Computation) (out : Computation) :
    TS signatures (.mono g :: Γ) runBody out →
    Γ[0]? = some (.mono f) →
    ∃ x y, req f x ∧ req g y ∧ Comp.le Common.model (bothCall f g x y) out := by
  intro typed cap
  obtain ⟨l,r,lt,rt,up⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
  have saved : (.mono g :: Γ)[1]? = some (.mono f) := cap
  obtain ⟨x,fx,lx⟩ := (call_shape _ 1 f l saved).mp lt
  obtain ⟨y,gy,ry⟩ := (call_shape _ 0 g r rfl).mp rt
  exact ⟨x,y,fx,gy,le_trans _ (Common.pair l.1 r.1,rowJoin l.2 r.2) _
    ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨lx.1,ry.1⟩,
      ActionScope.join_down lx.2 ry.2⟩ up⟩

def useRow (f x : Computation) (b : Bool) : Computation :=
  (Common.pair x.1 (.base .unit),rowJoin (call f x).2 (effect b))

theorem run_call_lower (f : Computation) (choice : Bool) (a c : Computation)
    (incomingCtx : List (Binding 1)) (thunk : TS signatures incomingCtx (thunkExpr choice) a)
    (callee : TS signatures [.mono f] (.lam runBody) (fnValue a c rowEmpty)) :
    ∃ x, req f x ∧ Comp.le Common.model (useRow f x choice) c := by
  obtain ⟨g,out,body,above⟩ := (Typing.lam_iff _ _ _ _).mp callee
  have arrow := (arrow_le g out a c _ _).mp above
  obtain ⟨x,y,fx,gy,lower⟩ := run_body [.mono f] f g out body rfl
  have ta : TS signatures incomingCtx (thunkExpr choice) g :=
    Yulang.I143.C687.Subsumption.typing thunk arrow.1
  have fixed := thunk_output_floor incomingCtx choice g y ta gy
  refine ⟨x,fx,le_trans _ _ _ ?_ (le_trans _ _ _ lower arrow.2.1)⟩
  exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨Common.subtype_refl _,fixed.1⟩,
    fun p h => h.imp id (fun eff => .inr (fixed.2 p eff))⟩

end Yulang.I145.C697.Batch
