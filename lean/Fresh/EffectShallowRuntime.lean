import Fresh.EffectShallowArms

/-! From the combined check to the shallow event machine and the
    enclosing loops. Only the selected invocation is required to
    have a first-order tail. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)
open Twice.Events (lift)

theorem compile_call {u w r a} {c : Raw [] u w r a} {o : Outer} {i v ans}
    (ok : o.infer (expand c) i v = some ans) :
    ∃ (p : Code [] u w r a) (j : Job a),
      build c = some p ∧ j.inputs = i ∧ j.program.core = linked p ∧
      (linked p).execute = interpret p id root Env.empty ∧ i.loop.infer = some j.cell ∧
      ∀ ρ, Center.Admits v ans.table ρ → o.Safe j ans v ρ := by
  obtain ⟨j,input,low,cell,safe⟩ := Outer.safe ok
  obtain ⟨p,m,eq⟩ := Option.map_eq_some_iff.mp ((erase c).symm.trans low)
  exact ⟨p,j,m,input,eq.symm,closed p,cell,safe⟩

theorem run_lift {n h : Nat} {α β : Type} (act : Route.Action n h α β)
    (stack : Route.Stack h β) (x : Trace n α) : Route.run act stack (lift x) = lift x := by
  induction x with
  | ret => exact Route.ret ..
  | ask _ _ _ ih => simp only [lift,Route.ask,ih]

namespace Invocation
variable {x : Invocation} {i : Inputs} {o : Outer} {v : Center.Declarations}
  {ans : Answer .atom}

theorem hide (ok : x.infer i o v = some ans) (ρ : Substitution) (t : Named.Value) :
    (∃ σ, (∀ j, j ≠ x.localId i → j ≠ ans.center → σ j = ρ j) ∧
      σ ans.center = t ∧ Center.Admits v ans.table σ) ↔
    ∃ τ, (∀ j, j ≠ x.localId i → τ j = ρ j) ∧ x.Typing i o v τ t := by
  have same (τ) : ans.Accepts v τ t ↔ x.Typing i o v τ t := by
    rw [← x.principal,ok]
    simp
  simp only [← same]
  constructor
  · rintro ⟨σ,agree,e,adm⟩
    refine ⟨fun j => if j = ans.center then ρ j else σ j,?_,σ,?_,e,adm⟩
    · intro j m
      by_cases eq : j = ans.center <;> simp [eq,agree j m]
    · exact fun _ ne => (ite_eq_right ne).symm
  · rintro ⟨τ,old,σ,agree,eq,adm⟩
    exact ⟨σ,fun j m ne => (agree j ne).trans (old j m),eq,adm⟩

theorem safe (ok : x.infer i o v = some ans) :
    x.Valid i o v ∧ ∃ (p : Binary) (c : Cell) (trace : Trace (plan p).sites Nat),
      build x.call = some p ∧ i.loop.infer = some c ∧
      (∀ {h} (target : Mark h) (escape : Escape (plan p).sites h Nat)
        (stack : Route.Stack h (Handler (plan p).sites h Nat)),
        Route.run applyArm (⟨target,.shallow,embed escape (p.arm id)⟩ :: stack)
          (p.emit id target) = lift trace) ∧
      ∀ ρ, Center.Admits v ans.table ρ → ∀ encode,
        (i.loop.run (home _) i.unit (o.relay encode trace) i.initial).Fits
          (c.remaining (o.rest (plan (decorated p)).rows) (home _)).Has
          (fun z => Center.Le v (token i.kind i.unit z.1) (Named.eval ρ x.answer) ∧
            Center.Le v (token i.kind i.unit z.2) (ρ ans.center)) := by
  obtain ⟨valid,p,c,built,cell,out⟩ := result ok
  refine ⟨valid,p,c,run p id root Env.empty,built,cell,?_,out⟩
  intro h target escape stack
  rw [Route.run,Binary.caught]
  exact run_lift applyArm stack (run p id root Env.empty)

end Invocation
end Fresh.Effect.Shallow
