import Fresh.EffectEchoRank

/-! Operation-local endofunctions. The caller chooses one α for f.
    The same arm must work for every α without inspecting it. -/
namespace Fresh.Effect.Twice
open Interval
open Named (Value)
open LetPoly (mono)

def endo (a : Named.Tree α) := Named.Tree.arr a a

def signature (a r : Named.Tree α) := Echo.Arm.signature (endo a) r

/-- Under λf. λk. λx., the supplied f is variable 2. -/
def calls : Nat → LetPoly.Expr
  | 0 => .var 0
  | n+1 => .app (.var 2) (calls n)

inductive Arm where
  | iterate (count : Nat)
  | constant (b : Base)
  | escape
  deriving DecidableEq, Repr

namespace Arm

def twice := iterate 2

def body : Arm → LetPoly.Expr
  | .iterate n => .app (.var 0) (.lam (calls n))
  | .constant b => .app (.var 0) (.lam (.lit b))
  | .escape => .var 1

def field (h : Arm) : RankTwo.Field :=
  ⟨signature (.var 0) (.var 1),.lam (.lam h.body)⟩

def record (h : Arm) : RankTwo.Record := ⟨[1],[],[h.field]⟩

def Valid (h : Arm) (v : Center.Declarations) :=
  ∀ a r, LetPoly.Typing v [] h.field.rhs (signature a r)

theorem generic_exact (h : Arm) (v) : RankTwo.generic v h.record = true ↔ h.Valid v := by
  rw [RankTwo.generic_exact]
  constructor
  · intro all a r
    let σ := fun i : Nat => if i = 0 then a else r
    exact all σ h.field (List.mem_singleton_self _) σ (fun _ _ => rfl)
  · rintro all _ f m σ _
    have eq : f = h.field := List.mem_singleton.mp m
    subst f
    exact all (σ 0) (σ 1)

theorem calls_typed (v) (a r : Value) (count : Nat) :
    LetPoly.Typing v [mono a,mono (.arr (endo a) r),mono (endo a)] (calls count) a := by
  induction count with
  | zero => exact ⟨_,_,rfl,rfl,Center.refl _ _⟩
  | succ _ ih => exact ⟨a,a,⟨_,_,rfl,rfl,Center.refl _ _⟩,ih,Center.refl _ _⟩

theorem iterate_valid (v n) : (iterate n).Valid v := by
  intro a r
  refine ⟨endo a,.arr (.arr (endo a) r) r,⟨.arr (endo a) r,r,?_,Center.refl _ _⟩,Center.refl _ _⟩
  exact ⟨endo a,r,⟨_,_,rfl,rfl,Center.refl _ _⟩,
    ⟨a,a,calls_typed v a r n,Center.refl _ _⟩,Center.refl _ _⟩

private theorem bounds {v a r h} (ok : LetPoly.Typing v [] (field h).rhs (signature a r)) :
    ∃ p k y, Center.Le v (endo a) p ∧ Center.Le v (.arr (endo a) r) k ∧
      LetPoly.Typing v [mono k,mono p] h.body y ∧ Center.Le v y r := by
  obtain ⟨p,b,bod,arrow⟩ := ok
  obtain ⟨k,y,term,inner⟩ := bod
  rw [signature,Echo.Arm.signature,Center.Le] at arrow
  have both := Center.trans inner arrow.2
  rw [Center.Le] at both
  exact ⟨p,k,y,arrow.1,both.1,term,both.2⟩

theorem no_constant (v b) : ¬ (constant b).Valid v := by
  intro valid
  obtain ⟨p,k,y,_,dom,term,_⟩ := bounds (valid (.arr .any .any) .any)
  obtain ⟨l,r,fn,lam,_⟩ := term
  have fn' : Center.Le v k (.arr l r) := by simpa [LetPoly.Typing,mono] using fn
  have arg := Center.trans dom fn'
  rw [Center.Le] at arg
  obtain ⟨x,t,lit,le⟩ := lam
  have arrow := Center.trans le arg.1
  rw [endo,Center.Le] at arrow
  have bad := Center.trans (show Center.Le v (.atom b) t from lit) arrow.2
  simp [Center.Le] at bad

theorem no_escape (v) : ¬ escape.Valid v := by
  intro valid
  obtain ⟨p,k,y,lo,_,term,hi⟩ := bounds (valid .any (.atom .int))
  have mid : Center.Le v p y := by simpa [body,LetPoly.Typing,mono] using term
  have bad := Center.trans lo (Center.trans mid hi)
  simp [endo,Center.Le] at bad

def count? : Arm → Option Nat
  | .iterate n => some n
  | _ => none

theorem count_exact (h : Arm) (v) :
    h.count?.isSome = true ↔ RankTwo.generic v h.record = true := by
  rw [generic_exact]
  cases h with
  | iterate n => exact iff_of_true rfl (iterate_valid _ _)
  | constant b => exact iff_of_false (by simp [count?]) (no_constant _ _)
  | escape => exact iff_of_false (by simp [count?]) (no_escape _)

theorem project {h : Arm} (ok : h.count?.isSome = true) (v : Center.Declarations)
    (ρ : Named.Env) (a : Value) :
    RankTwo.Projects [1] ρ h.field (signature a (ρ 1)) ∧
    LetPoly.Typing v [] h.field.rhs (signature a (ρ 1)) := by
  let σ := fun i : Nat => if i = 0 then a else ρ i
  have proj : RankTwo.Projects [1] ρ h.field (signature a (ρ 1)) := by
    refine ⟨σ,?_,rfl⟩
    intro i m
    cases List.mem_singleton.mp m
    rfl
  have made := (RankTwo.specialize v h.record).mp ((h.count_exact v).mp ok) ρ
  exact ⟨proj,RankTwo.projection made (List.mem_singleton_self _) proj⟩

end Arm
end Fresh.Effect.Twice
