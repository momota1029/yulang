import Fresh.EffectStateAction

/-! Type and value of every answer in a closed action. The interpreter
    under test uses the ordinary lowering and compiled Trace. -/
namespace Fresh.Effect.StateAction
open Interval
open Named (eval)
variable {h : StateHandler} {s : Cell} (kind : Nat → Base) (u : Nat)

/-- A direct specification of the result, independent of effect dispatch. -/
def answers (n : Nat) : (xs : StateAction) → Nat → Val n xs.shape
  | .done, _ => u
  | .put x xs, _ => (u,answers n xs x)
  | .get _ xs, old => (old,answers n xs old)

def finalValue : StateAction → Nat → Nat
  | .done, old => old
  | .put x xs, _ => xs.finalValue x
  | .get _ xs, old => xs.finalValue old

/-- Check the actual token returned at each get against that occurrence's
    demand, and the actual acknowledgment at each put. -/
def Valid (v : Center.Declarations) (ρ : Substitution) {n} :
    (xs : StateAction) → Val n xs.shape → Prop
  | .done, x => x = u
  | .put _ xs, r => r.1 = u ∧ Valid v ρ xs r.2
  | .get t xs, r => Center.Le v (.atom (kind r.1)) (eval ρ t) ∧ Valid v ρ xs r.2

private theorem compile_bind (ok : h.infer = some s) (xs : StateAction) (old)
    {n : Nat} (l : Layout (xs.plan s kind u).sites n) {α : Type}
    (f : Val n xs.shape → Trace n α) :
    h.run (home n) u (((xs.plan s kind u).lower.compile l root Env.empty).bind f) old =
    h.run (home n) u (f (xs.answers u n old)) (xs.finalValue old) := by
  induction xs generalizing α old with
  | done => rfl
  | put x xs ih =>
    simp only [plan,Plan.pair,Plan.send,Plan.lit,Expr.compile,Trace.bind,
      answers,finalValue]
    erw [StateHandler.write ok,Trace.assoc]
    exact ih x (right l) (fun y => f (u,y))
  | get t xs ih =>
    simp only [plan,Plan.pair,Plan.send,Plan.lit,Expr.compile,Trace.bind,
      answers,finalValue]
    erw [StateHandler.read ok,Trace.assoc]
    exact ih old (right l) (fun y => f (old,y))

theorem execute (ok : h.infer = some s) (xs : StateAction) (old) :
    let p := xs.plan s kind u
    h.run (home _) u p.execute old =
      .ret (xs.answers u p.sites old,xs.finalValue old) := by
  have e := compile_bind kind u ok xs old id Trace.ret
  rw [Trace.bind_ret] at e
  exact e

theorem valid {v ρ b} (n : Nat) (xs : StateAction) (old)
    (init : Center.Le v (.atom (kind old)) (ρ b)) (all : xs.Requires kind v ρ b) :
    xs.Valid kind u v ρ (xs.answers u n old) ∧
    Center.Le v (.atom (kind (xs.finalValue old))) (ρ b) := by
  induction xs generalizing old with
  | done => exact ⟨rfl,init⟩
  | put x xs ih =>
    obtain ⟨tail,last⟩ := ih x all.1 all.2
    exact ⟨⟨rfl,tail⟩,last⟩
  | get t xs ih =>
    obtain ⟨tail,last⟩ := ih old init all.2
    exact ⟨⟨Center.trans init all.1,tail⟩,last⟩

/-- Read the operation pair from the loop and type each literal using kind. -/
def prepare (loop : StateHandler) (xs : StateAction) (old : Nat) (base : Center.System)
    (reserved : List Nat) :=
  loop.infer.bind fun c =>
    loop.prepare (xs.source c kind u) (.atom (kind old)) base reserved

theorem prepare_exact (loop : StateHandler) (xs : StateAction) (old base reserved q) :
    xs.prepare kind u loop old base reserved = some q ↔
    ∃ c, loop.infer = some c ∧
      c.initialized (xs.plan c kind u) (.atom (kind old)) base reserved = q := by
  rw [prepare,Option.bind_eq_some_iff]
  apply exists_congr
  intro c
  apply and_congr_right
  intro ok
  simp only [StateHandler.prepare,ok,Option.bind_some,lower,unary,ite_true,Option.some.injEq]

theorem principal {xs : StateAction} {old base reserved q}
    (ok : xs.prepare kind u h old base reserved = some q) (v ρ) :
    (∃ out, q.infer v = some out ∧ Center.Admits v out ρ) ↔
      Center.Satisfies v base ρ ∧ Center.Le v (.atom (kind old)) (ρ q.center) ∧
      xs.Requires kind v ρ q.center := by
  obtain ⟨c,i,rfl⟩ := (prepare_exact ..).mp ok
  have idx : c.index = 0 := ((h.infer_exact c).mp i).elim And.left And.left
  exact (c.initialized_exact _ _ _ _ v ρ).trans
    (and_congr_right fun _ => and_congr_right fun _ => fits c kind u xs _ _ _ idx)

/-- Every admitted substitution validates the answers of the compiled
    program and its final contents, even when demands are open terms. -/
theorem checked {xs : StateAction} {old base reserved q v out ρ}
    (ok : xs.prepare kind u h old base reserved = some q)
    (solved : q.infer v = some out) (adm : Center.Admits v out ρ) :
    ∃ c p, h.infer = some c ∧ (xs.source c kind u).lower = some p ∧
      ∃ result last, h.run (home _) u p.execute old = .ret (result,last) ∧
        result = xs.answers u p.sites old ∧ last = xs.finalValue old ∧
        xs.Valid kind u v ρ result ∧ Center.Le v (.atom (kind last)) (ρ q.center) := by
  obtain ⟨_,init,all⟩ := (principal kind u ok v ρ).mp ⟨out,solved,adm⟩
  obtain ⟨c,i,_⟩ := (prepare_exact ..).mp ok
  exact ⟨c,_,i,lower c kind u xs,_,_,execute kind u i xs old,rfl,rfl,
    valid kind u _ xs old init all⟩

end Fresh.Effect.StateAction
