import Yulang.I145DataControlsC697

/-! A pure let instantiated independently at int and bool: same traversal,
no fixture-supplied scheme. Completeness covers both declarative let
branches and all value/row weakenings, not just the chosen letValue
derivation. -/
namespace Yulang.I145.C697.Emitter.Data.Controls

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Binding BindingTyping)
open Yulang.I144
open Yulang.I142.C677 (Declarative)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I145.C696.Readback.Escaping (IdBinding idValue mono_id poly_id)
open Yulang.I145.C696.Readback.RecordGap (lambda_pure)
open Yulang.I145.C697.Arrow (fnValue fixed_function evalRows)
open Yulang.I145.C696.Controls (polyId)
open C690.FamilySemantics (le_trans)
open Common (rowEmpty rowJoin)

abbrev T := @CommonEffectRecursiveSource.Typing 1

def polyCode : Code 0 := .pure (.pair (.base .int) (.base .bool))

theorem polymorphic_id_emits : candidate polyId = some polyCode := rfl

theorem application_below (slot : Binding 1) (idLike : IdBinding [] slot)
    (b : Inference.Base) (out : Computation) (t : T [] [slot] (.app (.var 0) (.lit b)) out) :
    Comp.le Common.model (pure (.base b)) out := by
  obtain ⟨a,c,r,fn,arg,check⟩ := (CommonEffectRecursiveSource.Typing.app_iff _ _ (.var 0) (.lit b) _).mp t
  obtain ⟨slot',lookup,h⟩ := (CommonEffectRecursiveSource.Typing.var_iff _ _ _ _).mp fn
  change some slot = some slot' at lookup
  obtain rfl := Option.some.inj lookup.symm
  obtain ⟨x,upper⟩ := idLike _ h
  have aLower := (CommonEffectRecursiveSource.Typing.lit_iff _ _ _ _).mp arg
  have invoke := (fixed_function x x (pure (.base b)) out rowEmpty).mp
    ⟨a,c,r,upper,aLower,check⟩
  exact le_trans _ x _ invoke.1 ⟨invoke.2.1,fun p hx => invoke.2.2 p (.inr hx)⟩

def body : Expr 1 := .pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool))
def value : Computation := pure (Common.pair (.base .int) (.base .bool))
def identity : Expr 1 := .lam (.var 0)

theorem poly_body_below (slot : Binding 1) (idLike : IdBinding [] slot)
    (out : Computation) (typed : T [] [slot] body out) :
    Comp.le Common.model value out := by
  obtain ⟨left,right,lt,rt,up⟩ := (CommonEffectRecursiveSource.Typing.pair_iff [] [slot]
    (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)) out).mp typed
  have il := application_below slot idLike .int left lt
  have bl := application_below slot idLike .bool right rt
  exact le_trans _ (Common.pair left.1 right.1,rowJoin left.2 right.2) _ 
    ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨il.1,bl.1⟩,Common.rowEmpty_le _⟩ up

theorem pure_type (arg : Computation) : T [] ([] : List (Binding 1)) identity (idValue arg) :=
  .lam (.var rfl (.mono (comp_refl _))) (comp_refl _)

theorem poly_call (base : Inference.Base) :
    T [] [.poly identity []] (.app (.var 0) (.lit base)) (pure (.base base)) := by
  let x : Computation := pure (.base base)
  exact .app (a := x) (b := x) (ef := rowEmpty)
    (.var rfl (.poly (pure_type x) (Common.rowLe_refl _))) (.lit (comp_refl _))
    ⟨Common.subtype_refl _,fun _ impossible => impossible.elim False.elim False.elim⟩

theorem typed_poly_pair : T [] [] (.letE identity body) value := by
  apply CommonEffectRecursiveSource.Typing.letValue (a := (idValue (pure (.base .unit))).1) rfl
    (pure_type (pure (.base .unit)))
  exact .pair (poly_call .int) (poly_call .bool)
    ⟨Common.subtype_refl _,fun _ impossible => impossible.elim False.elim False.elim⟩

theorem poly_model (out : Computation) :
    Declarative polyId out ↔
      ∃ free : Nat → Computation, Comp.le Common.model
        (polyCode.eval Common.model (decode Fin.elim0 free)) out := by
  change T [] [] (.letE identity body) out ↔ _
  constructor
  · intro typed
    refine ⟨fun _ => pure .bottom,?_⟩
    change Comp.le Common.model value out
    cases typed with
    | letValue _ _ b =>
      exact poly_body_below _ (poly_id [] []) out b
    | letComputed before b up =>
      rename_i rhs result
      change T [] [] (.lam (.var 0) : Expr 1) rhs at before
      have pureRhs := lambda_pure before
      have lo := poly_body_below _ (mono_id [] [] _ pureRhs) result b
      exact ⟨Common.subtype_trans lo.1 up.1,Common.rowEmpty_le _⟩
  · rintro ⟨_,below⟩
    exact Yulang.I143.C687.Subsumption.typing typed_poly_pair below

end Yulang.I145.C697.Emitter.Data.Controls
