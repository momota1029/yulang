import Fresh.EffectJointContract

/-! Agreement with the pure polymorphic calculus on declarations
    whose defaults contain no operations. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults

def Pure (ps : List Defaults.Field) :=
  ∀ p ∈ ps, ∀ rhs, p.fallback = some rhs → rhs.events = []

theorem pure_events {f : Function} (p : Pure f.params) (b : Poly.Uses) : events f b = [] := by
  induction b with
  | result => rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih => exact ih
  | call _ args _ ih =>
    have none : effectsFor (shape args) f.params = [] := by
      cases eq : effectsFor (shape args) f.params with
      | nil => rfl
      | cons o os =>
        have mem : o ∈ effectsFor (shape args) f.params := by rw [eq]; exact .head _
        obtain ⟨d,inList,rhs,fb,hit,_⟩ := (effects_exact ..).mp mem
        rw [p d inList rhs fb] at hit
        contradiction
    rw [events,none,ih]
    rfl

theorem pure_select {p : Defaults.Field} (h : ∀ rhs, p.fallback = some rhs → rhs.events = [])
    (r env) : p.select env r = Tree.lift (select env r p.erase) := by
  rw [Defaults.Field.select,select]
  cases e : r p.label with
  | some => simp only [Defaults.Field.erase,e]; rfl
  | none =>
    simp only [Defaults.Field.erase,e]
    cases d : p.fallback with
    | none => rfl
    | some rhs =>
      have pure := h rhs d
      cases rhs with
      | pure => rfl
      | ask => contradiction

theorem pure_capture {ps} (h : Pure ps) (xs body r vs env) :
    capture xs body r vs env ps =
      Tree.lift (Returned.capture xs body r vs env (ps.map Defaults.Field.erase)) := by
  induction ps generalizing env with
  | nil => rfl
  | cons p ps ih =>
    rw [capture,pure_select (h p (.head _)),List.map_cons,Returned.capture]
    cases select env r p.erase with
    | none => rfl
    | some v => exact ih (fun t mem => h t (.tail _ mem)) (set env p.name v)

theorem pure_invoke {f : Function} (h : Pure f.params) (env caller args) :
    f.invoke env caller args = Tree.lift (f.erase.invoke env caller args) := by
  rw [Function.invoke,Poly.Lambda.invoke]
  cases args.run caller with
  | none => rfl
  | some pair => exact pure_capture h ..

theorem pure_execute {f : Function} (h : Pure f.params) (env e b) :
    execute f env e b = Tree.lift (Poly.Uses.run f.erase env e b) := by
  induction b generalizing e with
  | result => rfl
  | letVal x rhs b ih =>
    rw [execute,Poly.Uses.run]
    cases rhs.run (store e) with
    | none => rfl
    | some v => exact ih (save e x (.scalar v))
  | call x args b ih =>
    rw [execute,Poly.Uses.run,pure_invoke h]
    cases f.erase.invoke env (store e) args with
    | none => rfl
    | some v => exact ih (save e x v)
  | apply x fn arg b ih =>
    rw [execute,Poly.Uses.run]
    cases e fn with
    | none => rfl
    | some g =>
      cases arg.run (store e) with
      | none => rfl
      | some v =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases g.apply v with
        | none => rfl
        | some r => exact ih (save e x r)

theorem Block.conservative (e : Block) (p : Pure e.fn.params) :
    e.infer = e.erase.solve.map (fun (a,n) => ⟨a,n,[]⟩) ∧ e.run = Tree.lift e.erase.run := by
  constructor
  · rw [infer,operations,pure_events p]
  · exact pure_execute p ..

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
