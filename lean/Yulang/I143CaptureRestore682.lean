import Yulang.I143AxesUpper680

/-! Remove the local side only when all actual names remain captured.
The check is structural and its soundness preserves the full syntax,
not only denotation. -/
namespace Yulang.I143.C682.CaptureRestore

open Core.PresenceGeneration (TyTerm RowTerm)
open C680.AxesUpper (drop)
open C679.DenseClauses (tyNames rowNames)

variable {α : Type} {n : Nat}

def external : α ⊕ Fin n → Bool
  | .inl _ => true
  | .inr _ => false

theorem row_closed (t : RowTerm (α ⊕ Fin n)) (h : (rowNames t).all external = true) :
    (t.subst drop).rename Sum.inl = t := by
  induction t with
  | empty => rfl
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => simp [rowNames,external] at h
  | join a b ha hb =>
    simp only [rowNames,List.all_append,Bool.and_eq_true] at h
    simp only [RowTerm.subst,RowTerm.rename,ha h.1,hb h.2]

theorem ty_closed (t : TyTerm (α ⊕ Fin n)) (h : (tyNames t).all external = true) :
    (t.subst drop).rename Sum.inl = t := by
  induction t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => simp [tyNames,external] at h
  | union a b ha hb | inter a b ha hb | pair a b ha hb | record _ a b ha hb | recordDefault _ a b ha hb =>
    simp only [tyNames,List.all_append,Bool.and_eq_true] at h
    simp only [TyTerm.subst,TyTerm.rename,ha h.1,hb h.2]
  | variant _ a ha | required _ a ha =>
    exact congrArg _ (ha h)
  | arrow a ri b ro ha hb =>
    simp only [tyNames,List.all_append,Bool.and_eq_true] at h
    simp only [TyTerm.subst,TyTerm.rename,ha h.1.1.1,row_closed ri h.1.1.2,hb h.1.2,row_closed ro h.2]
  | _ => rfl

def row (t : RowTerm (α ⊕ Fin n)) : Option (RowTerm α) :=
  if (rowNames t).all external then some (t.subst drop) else none

def ty (t : TyTerm (α ⊕ Fin n)) : Option (TyTerm α) :=
  if (tyNames t).all external then some (t.subst drop) else none

theorem row_exact (t : RowTerm (α ⊕ Fin n)) (v : RowTerm α) (h : row t = some v) :
    v.rename Sum.inl = t := by
  unfold row at h
  split at h
  · rename_i ok
    cases h
    exact row_closed t ok
  · contradiction

theorem ty_exact (t : TyTerm (α ⊕ Fin n)) (v : TyTerm α) (h : ty t = some v) :
    v.rename Sum.inl = t := by
  unfold ty at h
  split at h
  · rename_i ok
    cases h
    exact ty_closed t ok
  · contradiction

end Yulang.I143.C682.CaptureRestore
