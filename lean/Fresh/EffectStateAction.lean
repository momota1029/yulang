import Fresh.EffectStateCheck

/-! A fragment of closed Source expressions with known literal types.
    Each pair records an operation result and the rest of the answers.
    The literal table is arbitrary but fixed for an entire action. -/
namespace Fresh.Effect
open Interval
open Named (Term eval)

inductive StateAction where
  | done
  | put (x : Nat) (rest : StateAction)
  | get (demand : Term) (rest : StateAction)

namespace StateAction
variable (s : Cell) (kind : Nat → Base) (u : Nat)

def shape : StateAction → Shape
  | .done => .atom
  | .put _ xs | .get _ xs => .pair .atom xs.shape

def source : (xs : StateAction) → Source [] xs.shape
  | .done => .lit u
  | .put x xs => .pair (.send ⟨s.parent,[.atom (kind x)],s.put⟩ (.lit x)) (source xs)
  | .get t xs => .pair (.send ⟨s.parent,[t],s.get⟩ (.lit u)) (source xs)

def plan : (xs : StateAction) → Plan [] xs.shape
  | .done => .lit u
  | .put x xs => .pair (.send ⟨s.parent,[.atom (kind x)],s.put⟩ (.lit x)) (plan xs)
  | .get t xs => .pair (.send ⟨s.parent,[t],s.get⟩ (.lit u)) (plan xs)

theorem lower (xs : StateAction) :
    (xs.source s kind u).lower = some (xs.plan s kind u) := by
  induction xs with
  | done => rfl
  | put _ _ ih | get _ _ ih => simp only [source,plan,Source.lower,ih]; rfl

/-- Type requirements on each command independently of row inference. -/
def Requires (v : Center.Declarations) (ρ : Substitution) (b : Nat) : StateAction → Prop
  | .done => True
  | .put x xs => Center.Le v (.atom (kind x)) (ρ b) ∧ Requires v ρ b xs
  | .get t xs => Center.Le v (ρ b) (eval ρ t) ∧ Requires v ρ b xs

variable {n : Nat}

private theorem single (z : Place n) (i t b v ρ) (idx : s.index = 0) :
    s.Fits (.one z ⟨s.parent,[t],i⟩) z b v ρ ↔
      (i = s.put → Center.Le v (eval ρ t) (ρ b)) ∧
      (i = s.get → Center.Le v (ρ b) (eval ρ t)) := by
  simp [Cell.Fits,Cell.Reaches,Groups.one,Cell.write,Cell.read,Occurrence.mark,
    origin,Place.zone,idx]

private theorem empty (z : Place n) (b v ρ) : s.Fits .empty z b v ρ := by
  simp [Cell.Fits,Cell.Reaches,Groups.empty]

private theorem rows_exact (xs : StateAction) (l : Layout (xs.plan s kind u).sites n)
    (z : Place n) (b v ρ) (idx : s.index = 0) :
    s.Fits ((xs.plan s kind u).infer l z Facts.empty).1 z b v ρ ↔ xs.Requires kind v ρ b := by
  induction xs with
  | done => exact iff_true_intro (empty s z b v ρ)
  | put _ _ ih | get _ _ ih =>
    simp only [plan,Plan.pair,Plan.send,Plan.lit,seqRows,pureVal,Cell.combine,empty,
      single s z _ _ _ _ _ idx,ih,Requires,s.distinct,Ne.symm s.distinct,eval,
      true_implies,false_implies,true_and,and_true]

theorem fits (xs : StateAction) (b v ρ) (idx : s.index = 0) :
    s.Fits (xs.plan s kind u).rows (home _) b v ρ ↔ xs.Requires kind v ρ b :=
  rows_exact s kind u xs id (home _) b v ρ idx

private theorem arity (xs : StateAction) (l : Layout (xs.plan s kind u).sites n)
    (z : Place n) : ∀ o ∈ ((xs.plan s kind u).infer l z Facts.empty).1.slot s.parent,
      o.args.length = 1 := by
  induction xs with
  | done => simp [plan,Plan.lit,pureVal,Groups.empty]
  | put _ _ ih | get _ _ ih =>
    simp only [plan,Plan.pair,Plan.send,Plan.lit,seqRows,pureVal,Groups.merge,Groups.one,
      Groups.empty,ite_true,List.forall_mem_append,List.forall_mem_singleton,
      List.not_mem_nil,false_implies,implies_true,true_and,and_true,List.length_cons,
      List.length_nil]
    exact ih (right l)

theorem unary (xs : StateAction) :
    s.unary (xs.plan s kind u).rows (home _) = true := by
  rw [Cell.unary_exact]
  intro args m
  rw [Groups.capture_exact,Groups.capture_exact] at m
  rcases m with ⟨o,mem,_,rfl⟩ | ⟨o,mem,_,rfl⟩ <;>
    exact arity s kind u xs id (home _) o mem

end StateAction
end Fresh.Effect
