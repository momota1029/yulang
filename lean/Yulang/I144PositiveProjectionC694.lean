import Yulang.I144PositiveDataC694
import Yulang.CommonFiniteOptionalInspection

namespace Yulang.I144.C694
open Yulang.I141.C675 (Resolved)
open C693.GenericFamily (Decl)
open CommonEffectRecursiveSource (Typing)
open CommonEffectOutputWeakening (typing_weaken)
open Yulang.I143.C679.LetEta (comp_refl)
open CommonFiniteOptionalInspection
open Core.PresenceGeneration (Comp)

theorem record_field_head (label : Nat) (x y : Common.Ty) :
    Common.Subtype (Common.record label x y) (Common.required label x) := by
  intro depth
  exact (record_same_required_at_iff depth label x y x).mpr (CommonFinite.producerLe_refl _)

theorem record_field_tail (here sought : Nat) (x y payload : Common.Ty) (h : sought ≠ here)
    (known : Common.Subtype y (Common.required sought payload)) :
    Common.Subtype (Common.record here x y) (Common.required sought payload) :=
  fun depth => (record_other_required_at_iff depth here sought x y payload h).mpr (known depth)

theorem field_covariant (label : Nat) (x y : Common.Ty) (le : Common.Subtype x y) :
    Common.Subtype (Common.required label x) (Common.required label y) := by
  rw [← Common.required_as_width_tail,← Common.required_as_width_tail]
  exact Common.common_record_mono label le (Common.subtype_refl _)

def FieldChoice (label : Nat) (x : Closed) :=
  {v : Closed // Common.Subtype (eval x) (Common.required label (eval v))}

def findField (label : Nat) (x : Closed) : Option (FieldChoice label x) :=
  match x with
  | .required actual p =>
    if e : label = actual then some ⟨p,by subst actual; exact Common.subtype_refl _⟩
    else none
  | .record actual p tail =>
    if e : label = actual then some ⟨p,by subst actual; exact record_field_head label _ _⟩
    else (findField label tail).map fun a =>
      ⟨a.val,record_field_tail actual label _ _ _ e a.property⟩
  | .union a b => do
    let x ← findField label a
    let y ← findField label b
    let plus : Closed := .union x.val y.val
    let r : Common.Ty := Common.required label (eval plus)
    return ⟨plus,(Common.common_union_is_join _ _ r).mpr
      ⟨Common.subtype_trans x.property (field_covariant label _ _ (fun _ => CommonFinite.producerLe_union_left _ _)),
       Common.subtype_trans y.property (field_covariant label _ _ (fun _ => CommonFinite.producerLe_union_right _ _))⟩⟩
  | _ => none

variable {table : List (Decl 0)} {env : List Output} {a : Resolved s}

def fieldOne (label : Nat) (x : SourceCert table env a) : Option (SourceCert table env (.field label a)) := do
  let closed ← x.val.code
  let f ← findField label closed.val
  let typed := typing_weaken x.property (Common.model.required label (eval f.val),x.val.row.model)
    ⟨Eq.mp (congrArg (fun t : Common.Ty => Common.Subtype t (Common.required label (eval f.val)))
        closed.property) f.property,Common.rowLe_refl _⟩
  return ⟨⟨.reflect f.val,x.val.row⟩,.field typed
    ⟨by change Common.Subtype (eval f.val) (Shape.reflect f.val).model
        rw [Shape.reflect_exact]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

def PairView (v : Output) :=
  {p : Closed × Closed // v.model.1 = Common.model.pair (eval p.1) (eval p.2)}

def readPair (v : Output) : Option (PairView v) :=
  match v with
  | ⟨.code (.pair a b),_⟩ => some ⟨(a,b),rfl⟩
  | _ => none

def fstOne (x : SourceCert table env a) : Option (SourceCert table env (.fst a)) := do
  let pair ← readPair x.val
  let typed := typing_weaken x.property
    (Common.model.pair (eval pair.val.1) (eval pair.val.2),x.val.row.model)
    ⟨Eq.mpr (congrArg (fun t : Common.Ty =>
        Common.Subtype t (Common.model.pair (eval pair.val.1) (eval pair.val.2))) pair.property)
      (Common.subtype_refl _),Common.rowLe_refl _⟩
  return ⟨⟨.reflect pair.val.1,x.val.row⟩,.fst typed
    ⟨by change Common.Subtype (eval pair.val.1) (Shape.reflect pair.val.1).model
        rw [Shape.reflect_exact]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

def sndOne (x : SourceCert table env a) : Option (SourceCert table env (.snd a)) := do
  let pair ← readPair x.val
  let typed := typing_weaken x.property
    (Common.model.pair (eval pair.val.1) (eval pair.val.2),x.val.row.model)
    ⟨Eq.mpr (congrArg (fun t : Common.Ty =>
        Common.Subtype t (Common.model.pair (eval pair.val.1) (eval pair.val.2))) pair.property)
      (Common.subtype_refl _),Common.rowLe_refl _⟩
  return ⟨⟨.reflect pair.val.2,x.val.row⟩,.snd typed
    ⟨by change Common.Subtype (eval pair.val.2) (Shape.reflect pair.val.2).model
        rw [Shape.reflect_exact]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

end Yulang.I144.C694
