import Fresh.EffectEchoTerm

/-! The inner type is fresh at every request. The answer belongs
    to the enclosing computation and is fixed across projections. -/
namespace Fresh.Effect.Echo
open Interval
open Named (Value Term eval)
open LetPoly (mono)

inductive Arm where
  | resume (p : Pick 0)
  | exit (p : Pick 0)

namespace Arm

def body : Arm → LetPoly.Expr
  | .resume p => .app (.var 0) p.term
  | .exit p => p.term

def signature (x r : Named.Tree α) := Named.Tree.arr x (.arr (.arr x r) r)

def field (a : Arm) : RankTwo.Field :=
  ⟨signature (.var 0) (.var 1),.lam (.lam a.body)⟩

def record (a : Arm) : RankTwo.Record := ⟨[1],[],[a.field]⟩

def Valid (a : Arm) (v : Center.Declarations) :=
  ∀ x r, LetPoly.Typing v [] a.field.rhs (signature x r)

def check : Arm → Bool
  | .resume p => p.origin.isNone
  | .exit _ => false

theorem rank_exact (a : Arm) (v) : RankTwo.generic v a.record = true ↔ a.Valid v := by
  rw [RankTwo.generic_exact]
  constructor
  · intro h x r
    let σ := fun i : Nat => if i = 0 then x else r
    have ok := h σ a.field (List.mem_singleton_self _) σ (fun _ _ => rfl)
    exact ok
  · rintro h _ f m σ _
    have eq : f = a.field := List.mem_singleton.mp m
    subst f
    exact h (σ 0) (σ 1)

private theorem tracks (v k x) :
    Pick.Tracks v [mono k,mono x] x (Fin.elim0 : Fin 0 → Value) := by
  refine ⟨fun t => ?_,fun i => Fin.elim0 i⟩
  simp [LetPoly.Typing,mono]

private theorem bounds {v x r a} (ok : LetPoly.Typing v [] (field a).rhs (signature x r)) :
    ∃ p k y, Center.Le v x p ∧ Center.Le v (.arr x r) k ∧
      LetPoly.Typing v [mono k,mono p] a.body y ∧ Center.Le v y r := by
  obtain ⟨p,b,bod,arrow⟩ := ok
  obtain ⟨k,y,term,inner⟩ := bod
  rw [signature,Center.Le] at arrow
  have both := Center.trans inner arrow.2
  rw [Center.Le] at both
  exact ⟨p,k,y,arrow.1,both.1,term,both.2⟩

private theorem continuation {v k p t} (h : LetPoly.Typing v [mono k,mono p] (.var 0) t) :
    Center.Le v k t := by
  simpa [LetPoly.Typing,mono] using h

theorem check_exact (a : Arm) (v) : a.check = true ↔ a.Valid v := by
  cases a with
  | resume e =>
    rw [check,Option.isNone_iff_eq_none]
    constructor
    · intro eq x r
      refine ⟨x,.arr (.arr x r) r,⟨.arr x r,r,?_,Center.refl _ _⟩,Center.refl _ _⟩
      refine ⟨x,r,⟨_,_,rfl,rfl,Center.refl _ _⟩,?_,Center.refl _ _⟩
      apply (Pick.types (tracks _ _ _) e x).mpr
      rw [Pick.selection,eq]
      exact Center.refl _ _
    · intro all
      obtain ⟨p,k,y,_,dom,term,_⟩ := bounds (all (.arr .any .any) .any)
      obtain ⟨l,b,fn,arg,_⟩ := term
      have arrow := Center.trans dom (continuation fn)
      rw [Center.Le] at arrow
      have lower := (Pick.types (tracks _ _ _) e l).mp arg
      have le := Center.trans lower arrow.1
      rw [Pick.selection] at le
      cases eq : e.origin with
      | none => rfl
      | some b => simp [eq,Center.Le] at le
  | exit e =>
    refine iff_of_false (by simp [check]) ?_
    intro all
    obtain ⟨p,k,y,l,_,term,upper⟩ := bounds (all .any (.arr .any .any))
    have le := Center.trans ((Pick.types (tracks _ _ _) e y).mp term) upper
    rw [Pick.selection] at le
    cases eq : e.origin with
    | some b => simp [eq,Center.Le] at le
    | none =>
      rw [eq] at le
      have bad := Center.trans l le
      simp [Center.Le] at bad

theorem fast_rank (a : Arm) (v) : a.check = true ↔ RankTwo.generic v a.record = true :=
  (a.check_exact v).trans (a.rank_exact v).symm

theorem project {a : Arm} (ok : a.check = true) (v : Center.Declarations)
    (ρ : Named.Env) (x : Value) :
    RankTwo.Projects [1] ρ a.field (signature x (ρ 1)) ∧
    LetPoly.Typing v [] a.field.rhs (signature x (ρ 1)) := by
  let σ := fun i : Nat => if i = 0 then x else ρ i
  have proj : RankTwo.Projects [1] ρ a.field (signature x (ρ 1)) := by
    refine ⟨σ,?_,rfl⟩
    intro i m
    cases List.mem_singleton.mp m
    rfl
  have made := (RankTwo.specialize v a.record).mp ((a.fast_rank v).mp ok) ρ
  exact ⟨proj,RankTwo.projection made (List.mem_singleton_self _) proj⟩

end Arm
end Fresh.Effect.Echo
