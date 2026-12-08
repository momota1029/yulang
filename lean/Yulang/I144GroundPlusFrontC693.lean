import Yulang.I144FamilyCoveragePlusC693

/-! A new dispatch uses a guarded arm witness where a source mask proves
that neither operation-local binder is observable. The original ground
entry remains the fallback, without re-labeling any rejection or residual. -/
namespace Yulang.I144.C693.GroundSchema.Plus
open C690.Fragment (Program F test expr)
open C690.Interface (Typed Valuation)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Computation)
open GenericFamily (compilePlus coversPlus supportedHandlers)

def supported (i : Input s) : Bool := supportedHandlers (schema i.declarations) i.body

def generate (i : Input s) : Option (Root i) :=
  compilePlus (env s (schema i.declarations) i.context) i.body

theorem generated (i : Input s) (inside : F (.ground (n := n) i)) (ok : supported i = true) :
    ∃ p, generate i = some p := by
  have shape : expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body = true :=
    (Bool.and_eq_true_iff.mp inside).2
  exact coversPlus i.body (env s (schema i.declarations) i.context) (i.context.map (fun _ => .ordinary)) false
    (by simp [env]) (by rw [schema_length]; exact shape) ok

def atGround (i : Input s) : View (.ground (n := n) i) :=
  let old := GroundSchema.run (Program.ground (n := n) i)
  if safeHandlers i || old.rejects then old
  else if test (Program.ground (n := n) i) && supported i then
    match generate i with
    | some p => .guarded i p
    | none => old
  else old

def run (i : Program s n) : View i :=
  match i with
  | .ground i => atGround i
  | .family i => GroundSchema.run (.family i)

theorem inherited_safe (i : Input s) (yes : safeHandlers i = true) :
    run (Program.ground (n := n) i) = GroundSchema.run (Program.ground (n := n) i) := by
  simp [run,atGround,yes]

theorem inherited_unsupported (i : Input s) (no : supported i = false) :
    run (Program.ground (n := n) i) = GroundSchema.run (Program.ground (n := n) i) := by
  simp [run,atGround,no]

theorem actual_added_plan (i : Input s) (inside : F (Program.ground (n := n) i))
    (prevMissing : safeHandlers i = false) (support : supported i = true)
    (notRejected : (GroundSchema.run (Program.ground (n := n) i)).rejects = false) :
    ∃ p, run (Program.ground (n := n) i) = .guarded i p := by
  obtain ⟨p,built⟩ := generated i inside support
  change test (Program.ground (n := n) i) = true at inside
  exact ⟨p,by simp [run,atGround,prevMissing,notRejected,inside,support,built]⟩

theorem actual_principal (i : Input s) (inside : F (Program.ground (n := n) i))
    (support : supported i = true) (inhab : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    ∃ a ∈ (run (Program.ground (n := n) i)).plans, ∀ v out,
      Typed (Program.ground (n := n) i) v out ↔ a.Up v out := by
  cases prev : safeHandlers i with
  | true =>
    rw [inherited_safe i prev]
    exact GroundSchema.actual_ground_principal i inside prev inhab
  | false =>
    have good : (GroundSchema.run (Program.ground (n := n) i)).rejects = false := by
      apply Bool.eq_false_iff.mpr
      intro no
      obtain ⟨v,out,typed⟩ := inhab
      exact GroundSchema.rejects_safe _ _ no v out typed
    obtain ⟨p,built⟩ := actual_added_plan i inside prev support good
    rw [built]
    exact ⟨_,List.mem_singleton_self _,plan_exact i p⟩

theorem actual_exact (i : Input s) (inside : F (Program.ground (n := n) i))
    (support : supported i = true) (v : Valuation (Program.ground (n := n) i)) (out : Computation) :
    Typed (Program.ground (n := n) i) v out ↔
      ∃ a ∈ (run (Program.ground (n := n) i)).plans, a.Up v out := by
  constructor
  · intro typed
    obtain ⟨a,actual,models⟩ := actual_principal i inside support ⟨v,out,typed⟩
    exact ⟨a,actual,(models v out).mp typed⟩
  · rintro ⟨a,_,h⟩
    exact C691.indexed_up_sound _ a v out h

end Yulang.I144.C693.GroundSchema.Plus
