import Yulang.I144GroundSchemaProfileC693

/-! Ground bridge at every source scope. Requests may instantiate arbitrary
finite lists of private annotation locals. A handler over such a declaration
is outside this guarded compiler and keeps the prior result verbatim. -/
namespace Yulang.I144.C693.GroundSchema
open C690.Fragment (Program F test expr)
open C690.Interface (Typed Valuation)
open C691 (Scheme)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input External Declarative declaredContext)
open Yulang.I143.C679.LetEta (comp_refl)
open GenericFamily (Decl Packet Slot decode compile covers zeroHandlers)

def env (s : Nat) (rows : List (Decl 0)) (ctx : List External) : List (Slot rows s Unit) :=
  ctx.map (fun value => .mono (fun _ _ => value.eval s))

theorem decode_env (rows : List (Decl 0)) (i : Input s) :
    decode (env s rows i.context) Fin.elim0 () = declaredContext i := by
  simp only [env,decode,List.map_map,declaredContext]
  rfl

abbrev Root (i : Input s) :=
  Packet (schema i.declarations) Unit (decode (env s (schema i.declarations) i.context)) i.body.embed

def safeHandlers (i : Input s) : Bool := zeroHandlers (schema i.declarations) i.body

def generate (i : Input s) : Option (Root i) :=
  compile (env s (schema i.declarations) i.context) i.body

theorem generated_covered (i : Input s) (inside : F (.ground (n := n) i)) (supported : safeHandlers i = true) :
    ∃ p, generate i = some p := by
  have shape : expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body = true :=
    (Bool.and_eq_true_iff.mp inside).2
  exact covers i.body (env s (schema i.declarations) i.context) (i.context.map (fun _ => .ordinary)) false
    (by simp [env]) (by rw [schema_length]; exact shape) supported

theorem semantic_projection (i : Input s) (p : Root i) (out : Computation) :
    Declarative i out ↔ ∃ w : p.Param, p.check Fin.elim0 () w ∧ Comp.le Common.model (p.read Fin.elim0 () w) out := by
  have result := p.exact Fin.elim0 () out
  change CommonEffectRecursiveSource.Typing
    (GenericFamily.semantics (schema i.declarations) Fin.elim0)
    (decode (env s (schema i.declarations) i.context) Fin.elim0 ()) i.body.embed out ↔ _ at result
  rw [interpret_schema,decode_env] at result
  exact result

def scheme (i : Input s) (p : Root i) : Scheme (.ground (n := n) i) where
  Params _ := {w : p.Param // p.check Fin.elim0 () w}
  instantiate _ w := p.read Fin.elim0 () w.val
  sound _ w := (semantic_projection i p _).mpr ⟨w.val,w.property,comp_refl _⟩

theorem plan_exact (i : Input s) (p : Root i) (v : Valuation (.ground (n := n) i)) (out : Computation) :
    Typed (.ground (n := n) i) v out ↔ (scheme (n := n) i p).Up v out :=
  (semantic_projection i p out).trans ⟨fun ⟨w,h,le⟩ => ⟨⟨w,h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.val,w.property,le⟩⟩

inductive View : Program s n → Type 1 where
  | old {i : Program s n} : GenericFamily.View i → View i
  | guarded (i : Input s) : Root i → View (Program.ground (n := n) i)

def atGround (i : Input s) : View (.ground (n := n) i) :=
  let old := GenericFamily.run (Program.ground (n := n) i)
  if old.rejects then .old old
  else if test (Program.ground (n := n) i) && safeHandlers i then
    match generate i with
    | some p => .guarded i p
    | none => .old old
  else .old old

def run (i : Program s n) : View i :=
  match i with
  | .ground i => atGround i
  | .family i => .old (GenericFamily.run (.family i))

def View.plans : {i : Program s n} → View i → List (Scheme i)
  | _,.old x => x.plans
  | _,.guarded i p => [scheme i p]

def View.rejects : {i : Program s n} → View i → Bool
  | _,.old x => x.rejects
  | _,.guarded _ _ => false

theorem actual_ground_plan (i : Input s) (inside : F (Program.ground (n := n) i))
    (supported : safeHandlers i = true)
    (kept : (GenericFamily.run (Program.ground (n := n) i)).rejects = false) :
    ∃ p, run (Program.ground (n := n) i) = .guarded i p := by
  obtain ⟨p,built⟩ := generated_covered i inside supported
  change test (Program.ground (n := n) i) = true at inside
  exact ⟨p,by simp [run,atGround,inside,supported,built,kept]⟩

theorem actual_ground_principal (i : Input s) (inside : F (Program.ground (n := n) i))
    (supported : safeHandlers i = true) (inhabited : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    ∃ a ∈ (run (Program.ground (n := n) i)).plans, ∀ v out,
      Typed (Program.ground (n := n) i) v out ↔ a.Up v out := by
  have noReject : (GenericFamily.run (Program.ground (n := n) i)).rejects = false := by
    apply Bool.eq_false_iff.mpr
    intro no
    obtain ⟨v,out,typed⟩ := inhabited
    exact GenericFamily.actual_rejected_safe _ no v out typed
  obtain ⟨p,built⟩ := actual_ground_plan i inside supported noReject
  rw [built]
  exact ⟨_,List.mem_singleton_self _,plan_exact i p⟩

theorem actual_ground_exact (i : Input s) (inside : F (Program.ground (n := n) i))
    (supported : safeHandlers i = true) (v : Valuation (Program.ground (n := n) i)) (out : Computation) :
    Typed (Program.ground (n := n) i) v out ↔
      ∃ a ∈ (run (Program.ground (n := n) i)).plans, a.Up v out := by
  constructor
  · intro typed
    obtain ⟨a,actual,exact⟩ := actual_ground_principal i inside supported ⟨v,out,typed⟩
    exact ⟨a,actual,(exact v out).mp typed⟩
  · rintro ⟨a,_,h⟩
    exact C691.indexed_up_sound _ a v out h

theorem rejects_safe (i : Program s n) (view : View i) (h : view.rejects = true) :
    ∀ v out, ¬ Typed i v out := by
  cases view with
  | guarded => contradiction
  | old x => exact GenericFamily.rejected_safe i x h

theorem zero_local_supported (i : Input s) (zero : ∀ d ∈ i.declarations, d.locals = 0) :
    safeHandlers i = true :=
  GenericFamily.zeroHandlers_of_table _ _ (schema_zero _ zero)

theorem retains_private_handler (i : Input s) (unsupported : safeHandlers i = false) :
    run (Program.ground (n := n) i) = .old (GenericFamily.run (Program.ground (n := n) i)) := by
  simp [run,atGround,unsupported]

end Yulang.I144.C693.GroundSchema
