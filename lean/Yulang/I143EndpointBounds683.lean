import Yulang.I143TagBarrier683

/-! A separate extremum certificate. Both bounds are achieved by oriented
endpoint assignments; no tag-transfer premise or new typing rule is used. -/
namespace Yulang.I143.C683.EndpointBounds

open Common (Ty Subtype)
open C682
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)

variable {n : Nat} {α : Type}
abbrev Val (n : Nat) := Fin n → Ty

def ordered (p : Bool) (x y : Ty) : Prop :=
  if p then Subtype x y else Subtype y x

def endpoint (axis : Fin n → Bool) (k : Bool) (i : Fin n) : Ty :=
  if axis i = k then .top else .bottom

theorem minimal (axis : Fin n → Bool) (v : Val n) :
    ∀ i, ordered (axis i) (endpoint axis false i) (v i) := by
  intro i; cases bit : axis i <;>
    simp [ordered,endpoint,bit,CommonEffectTypeNormalisation.subtype_top,CommonEffectTypeNormalisation.bottom_subtype]

theorem maximal (axis : Fin n → Bool) (v : Val n) :
    ∀ i, ordered (axis i) (v i) (endpoint axis true i) := by
  intro i; cases bit : axis i <;>
    simp [ordered,endpoint,bit,CommonEffectTypeNormalisation.subtype_top,CommonEffectTypeNormalisation.bottom_subtype]

inductive Expr (axis : Fin n → Bool) (α : Type) : Bool → Type
  | slot {p : Bool} (i : Fin n) : axis i = p → Expr axis α p
  | fixed {p : Bool} : TyTerm α → Expr axis α p
  | pair {p : Bool} : Expr axis α p → Expr axis α p → Expr axis α p
  | variant {p : Bool} : Nat → Expr axis α p → Expr axis α p
  | fn {p : Bool} : Expr axis α (!p) → RowTerm α → Expr axis α p → RowTerm α → Expr axis α p
  | record {p : Bool} : Nat → Expr axis α p → Expr axis α p → Expr axis α p
  | defaulted {p : Bool} : Nat → Expr axis α p → Expr axis α p → Expr axis α p
  | un {p : Bool} : Expr axis α p → Expr axis α p → Expr axis α p
  | meet {p : Bool} : Expr axis α p → Expr axis α p → Expr axis α p

variable {axis : Fin n → Bool}

def Expr.code : {p : Bool} → Expr axis α p → TyTerm (α ⊕ Fin n)
  | _, .slot i _ => .var (.inr i)
  | _, .fixed t => t.rename Sum.inl
  | _, .pair x y => .pair x.code y.code
  | _, .variant l x => .variant l x.code
  | _, .fn x ri y ro => .arrow x.code (ri.rename Sum.inl) y.code (ro.rename Sum.inl)
  | _, .record l x y => .record l x.code y.code
  | _, .defaulted l x y => .recordDefault l x.code y.code
  | _, .un x y => .union x.code y.code
  | _, .meet x y => .inter x.code y.code

def Expr.cut (k : Bool) : {p : Bool} → Expr axis α p → TyTerm α
  | _, .slot i _ => if axis i = k then .top else .bottom
  | _, .fixed t => t
  | _, .pair x y => .pair (x.cut k) (y.cut k)
  | _, .variant l x => .variant l (x.cut k)
  | _, .fn x ri y ro => .arrow (x.cut k) ri (y.cut k) ro
  | _, .record l x y => .record l (x.cut k) (y.cut k)
  | _, .defaulted l x y => .recordDefault l (x.cut k) (y.cut k)
  | _, .un x y => .union (x.cut k) (y.cut k)
  | _, .meet x y => .inter (x.cut k) (y.cut k)

def Expr.value {p : Bool} (x : Expr axis α p) (e : α → Computation) (v : Val n) : Ty :=
  x.code.eval Common.model (localEnv e v)

theorem Expr.interp {p : Bool} (x : Expr axis α p) (e : α → Computation) (k : Bool) :
    (x.cut k).eval Common.model e = x.value e (endpoint axis k) := by
  induction x with
  | slot i h =>
    change (if axis i = k then (.top : TyTerm α) else .bottom).eval Common.model e = endpoint axis k i
    unfold endpoint
    split <;> rfl
  | fixed t => simp [Expr.cut,Expr.value,Expr.code,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
  | fn x ri y ro ix iy =>
    simp [Expr.cut,Expr.value,Expr.code,TyTerm.eval,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl,ix,iy]
  | pair x y ix iy | record l x y ix iy | defaulted l x y ix iy | un x y ix iy | meet x y ix iy =>
    simp [Expr.cut,Expr.value,Expr.code,TyTerm.eval,ix,iy]
  | variant l x ix => simp [Expr.cut,Expr.value,Expr.code,TyTerm.eval,ix]

theorem Expr.monotone {p : Bool} (x : Expr axis α p) (e : α → Computation) {u v : Val n}
    (h : ∀ i, ordered (axis i) (u i) (v i)) : ordered p (x.value e u) (x.value e v) := by
  induction x with
  | slot i eq =>
    have k := h i
    rwa [eq] at k
  | fixed t =>
    cases p <;> simpa [ordered,Expr.value,Expr.code,TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl] using
      Common.subtype_refl (t.eval Common.model e)
  | fn x ri y ro ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl] at * <;>
      exact C679.ArrowJoin.arrow_mono _ _ ix iy
  | pair x y ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact (Common.common_pair_iff _ _ _ _).mpr ⟨ix,iy⟩
  | variant l x ix =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact (Common.common_variant_iff l _ _).mpr ix
  | record l x y ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact Common.common_record_mono l ix iy
  | defaulted l x y ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact Common.common_default_mono l ix iy
  | un x y ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact Common.common_union_mono ix iy
  | meet x y ix iy =>
    cases ‹Bool› <;> simp [ordered,Expr.value,Expr.code,TyTerm.eval] at * <;>
      exact Common.common_inter_mono ix iy

theorem Expr.lower_exact (x : Expr axis α true) (e : α → Computation) (q : Ty) :
   (∀ v, Subtype q (x.value e v)) ↔ Subtype q ((x.cut false).eval Common.model e) := by
  rw [x.interp]
  exact ⟨fun h => h _,fun h v => Common.subtype_trans h (x.monotone e (minimal axis v))⟩

theorem Expr.upper_exact (x : Expr axis α true) (e : α → Computation) (q : Ty) :
   (∀ v, Subtype (x.value e v) q) ↔ Subtype ((x.cut true).eval Common.model e) q := by
  rw [x.interp]
  exact ⟨fun h => h _,fun h v => Common.subtype_trans (x.monotone e (maximal axis v)) h⟩

end Yulang.I143.C683.EndpointBounds
