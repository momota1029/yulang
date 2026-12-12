import Fresh.ScalarCompiler

/-! A direct checker for scalar expressions, including the operands
    that can be ignored when predicting a result shape. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Yulang

abbrev Env := Row Scalar
variable {k : Nat} {le : Order k}

def context (env : Env) : Context k := fun i => (env i).map Scalar.ref

def check (env : Env) : Term → Option Scalar
  | .num _ => some .int
  | .bit _ => some .bool
  | .var i => env i
  | .add a b =>
    if check env a = some .int ∧ check env b = some .int then some .int else none
  | .zero a => if check env a = some .int then some .bool else none
  | .bind i a b => (check env a).bind fun c => check (save env i c) b

theorem context_save (env i c) :
    context (k := k) (save env i c) = put (context env) i c.ref := by
  funext j
  by_cases h : i = j <;> simp [context,save,put,overlay,single,h]

theorem sub (ok : Proper le) (a b : Scalar) : le a.ref b.ref ↔ a = b := by
  cases a <;> cases b <;>
    first | exact iff_of_true (ok.refl _) rfl | exact iff_of_false ok.noBool (by decide)
          | exact iff_of_false ok.noInt (by decide)

theorem typed (ok : Proper le) (env : Env) (a : Term) (t) :
    a.Types le (context env) t ↔ ∃ c, check env a = some c ∧ t = c.ref := by
  induction a generalizing env t with
  | num | bit => simp [Term.Types,check,Scalar.ref]
  | var i =>
    simp only [Term.Types,context,check,Option.map_eq_some_iff]
    exact exists_congr fun _ => and_congr_right' Eq.comm
  | add a b ia ib =>
    rw [Term.Types,check]
    constructor
    · rintro ⟨x,hx,y,hy,l,r,rfl⟩
      obtain ⟨c,hc,rfl⟩ := (ia ..).mp hx
      obtain ⟨d,hd,rfl⟩ := (ib ..).mp hy
      have ec := (sub ok c .int).mp l
      have ed := (sub ok d .int).mp r
      exact ⟨.int,by simp [hc,hd,ec,ed],rfl⟩
    · rintro ⟨c,h,rfl⟩
      split at h
      next eq =>
        cases h
        exact ⟨_,(ia ..).mpr ⟨.int,eq.1,rfl⟩,_,(ib ..).mpr ⟨.int,eq.2,rfl⟩,
          ok.refl _,ok.refl _,rfl⟩
      contradiction
  | zero a ih =>
    rw [Term.Types,check]
    constructor
    · rintro ⟨x,hx,l,rfl⟩
      obtain ⟨c,hc,rfl⟩ := (ih ..).mp hx
      exact ⟨.bool,by simp [hc,(sub ok c .int).mp l],rfl⟩
    · rintro ⟨c,h,rfl⟩
      split at h
      next eq =>
        cases h
        exact ⟨_,(ih ..).mpr ⟨.int,eq,rfl⟩,ok.refl _,rfl⟩
      contradiction
  | bind i a b ia ib =>
    simp only [Term.Types,check,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨x,h,rest⟩
      obtain ⟨c,hc,rfl⟩ := (ia ..).mp h
      rw [← context_save] at rest
      obtain ⟨d,hd,eq⟩ := (ib ..).mp rest
      exact ⟨_,⟨c,hc,hd⟩,eq⟩
    · rintro ⟨d,⟨c,hc,hd⟩,eq⟩
      exact ⟨_,(ia ..).mpr ⟨c,hc,rfl⟩,by rw [← context_save]; exact (ib ..).mpr ⟨d,hd,eq⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
