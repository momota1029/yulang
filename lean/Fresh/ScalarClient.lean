import Fresh.ScalarLocal

/-! Check a fixed list of scalar call signatures without invoking
    the regular type solver on the client. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Yulang Fresh.Interval
variable {k : Nat} {S : Type}

def locals (env : Env) : Poly.Locals k :=
  fun i => (env i).map fun c => Poly.plain c.ref

theorem locals_save (env i c) :
    locals (k := k) (save env i c) = save (locals env) i (Poly.plain c.ref) := by
  funext j
  by_cases h : i = j <;> simp [locals,save,overlay,single,h]

theorem ctx (env : Env) : Poly.ctx (locals env) = context (k := k) env := by
  funext i
  cases h : env i <;> simp [Poly.ctx,scalars,locals,context,h,Poly.plain]

def run (env : Env) : Uses [] → Route → Option Scalar
  | .result i, [] => env i
  | .letVal x rhs b, r => (check env rhs).bind fun c => run (save env x c) b r
  | .invoke x i arg b, (j,sig) :: r =>
    if i = j ∧ check env arg = some sig.arg then run (save env x sig.out) b r else none
  | _, _ => none

theorem route (env : Env) (b : Uses []) (r : Route) {c}
    (h : run env b r = some c) : r ∈ b.routes := by
  induction b generalizing env r with
  | result => cases r <;> first | exact List.Mem.head _ | contradiction
  | letVal _ _ _ ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,rest⟩ := h
    exact ih _ _ rest
  | invoke x i arg b ih =>
    cases r with
    | nil => contradiction
    | cons d r =>
      obtain ⟨j,sig⟩ := d
      rw [run] at h
      split at h
      next hit => exact (Uses.invoke_routes ..).mpr ⟨sig,r,ih _ _ h,by rw [hit.1]⟩
      contradiction
  | apply => cases r <;> contradiction
  | call _ i => exact Fin.elim0 i

theorem models (Γ : Context k) (tag rows) (m : Graph 0 S) (v)
    (bare : RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v)
    (env : Env) (b : Uses []) (a : Slots k b.count) (r : Route)
    (mem : r ∈ b.routes) (z : Slot k) :
    Poly.Models (b.compile Γ tag (locals env) a r) rows m v z ↔
      ∃ c, run env b r = some c ∧ z = ⟨c.ref,0⟩ := by
  have ok := proper bare
  induction b generalizing env r with
  | result i =>
    obtain rfl : r = [] := List.mem_singleton.mp mem
    cases z with
    | mk t n =>
      cases h : env i with
      | none => simp [Uses.compile,locals,h,Poly.Models,run]
      | some c =>
        simp [Uses.compile,locals,h,Poly.Models,run,Poly.plain]
        constructor
        · rintro ⟨_,⟨rfl,rfl⟩,eq,_⟩
          exact ⟨eq.symm,rfl⟩
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,⟨rfl,rfl⟩,rfl,(Poly.seed_exact ..).mpr ⟨bare,fun _ bad => by contradiction⟩⟩
  | letVal x rhs b ih =>
    rw [Uses.compile,Poly.before_exact,run]
    simp only [Term.exact,ctx,typed ok,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,⟨c,h,rfl⟩,rest⟩
      rw [← locals_save] at rest
      obtain ⟨d,hd,eq⟩ := (ih _ _ _ mem).mp rest
      exact ⟨_,⟨c,h,hd⟩,eq⟩
    · rintro ⟨d,⟨c,h,hd⟩,eq⟩
      exact ⟨_,⟨c,h,rfl⟩,by rw [← locals_save]; exact (ih _ _ _ mem).mpr ⟨d,hd,eq⟩⟩
  | invoke x i arg b ih =>
    obtain ⟨sig,tail,hit,rfl⟩ := (Uses.invoke_routes ..).mp mem
    rw [Uses.compile,Poly.before_exact,run]
    simp only [argument_exact,ctx,typed ok,← locals_save,ih (save env x sig.out) a tail hit,true_and]
    constructor
    · rintro ⟨_,⟨_,⟨c,h,rfl⟩,bound⟩,d,hd,eq⟩
      refine ⟨d,?_,eq⟩
      simp [h,(sub ok c sig.arg).mp bound,hd]
    · rintro ⟨d,hd,eq⟩
      split at hd
      next h => exact ⟨(),⟨_,⟨sig.arg,h,rfl⟩,ok.refl _⟩,d,hd,eq⟩
      contradiction
  | apply x f arg b ih =>
    rw [Uses.compile,Poly.before_exact]
    simp only [Poly.step_exact,run,reduceCtorEq,false_and,exists_false,iff_false]
    rintro ⟨_,⟨g,h,_,_,_,⟨lt,_⟩,_⟩,_⟩
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.not_lt_zero _ lt
  | call _ i => exact Fin.elim0 i

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
