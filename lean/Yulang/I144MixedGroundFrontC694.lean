import Yulang.I144ArmPolicyCoverageC694
import Yulang.I144ReifiedPolicyC694

namespace Yulang.I144.C694.Mixed
open C690.Fragment (Program F expr test)
open C690.Interface (Typed Valuation)
open Yulang.I142.C677 (Input)
open C693.GroundSchema (Root View schema env plan_exact)
open CommonEffectRequestGeneration (Computation)

def supported (i : Input s) : Bool :=
  Policy.supportedWith (schema i.declarations) discoverMixed i.body

def generate (i : Input s) : Option (Root i) :=
  Policy.compileWith discoverMixed (env s (schema i.declarations) i.context) i.body

theorem generated (i : Input s) (inside : F (.ground (n := n) i)) (ok : supported i = true) :
    ∃ p, generate i = some p := by
  have shape : expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body = true :=
    (Bool.and_eq_true_iff.mp inside).2
  exact Policy.coversWith discoverMixed i.body (env s (schema i.declarations) i.context)
    (i.context.map (fun _ => .ordinary)) false (by simp [env])
    (by rw [C693.GroundSchema.schema_length]; exact shape) ok

def probe (cut credit : Nat) (i : Input s) : Nat × Option (Positive i) :=
  Policy.runWith cut credit i reifyMixed

def atGround (cut credit : Nat) (i : Input s) : View (Program.ground (n := n) i) :=
  if C693.GroundSchema.Plus.supported i then C694.runGroundSearch cut credit i
  else if test (Program.ground (n := n) i) && supported i then
    match generate i with
    | none => C693.GroundSchema.Plus.run (.ground i)
    | some packet =>
      match (probe cut credit i).2 with
      | some _ => .guarded i packet
      | none =>
        let before := C693.GroundSchema.Plus.run (Program.ground (n := n) i)
        if before.rejects then before else .guarded i packet
  else C693.GroundSchema.Plus.run (.ground i)

def run (cut credit : Nat) (i : Program s n) : View i :=
  match i with
  | .family i => C693.GroundSchema.Plus.run (.family i)
  | .ground i => atGround cut credit i

theorem inherited (cut credit : Nat) (i : Input s)
    (covered : C693.GroundSchema.Plus.supported i = true) :
    run cut credit (Program.ground (n := n) i) = C693.GroundSchema.Plus.run (.ground i) := by
  simp [run,atGround,covered,actual_search_entire_view]

theorem unsupported_unchanged (cut credit : Nat) (i : Input s) (no : supported i = false) :
    run cut credit (Program.ground (n := n) i) = C693.GroundSchema.Plus.run (.ground i) := by
  cases old : C693.GroundSchema.Plus.supported i
  · simp [run,atGround,old,no]
  · exact inherited cut credit i old

theorem configured_refusal_unchanged (cut credit : Nat) (i : Input s)
    (refused : (C693.GroundSchema.Plus.run (Program.ground (n := n) i)).rejects = true) :
    run cut credit (Program.ground (n := n) i) = C693.GroundSchema.Plus.run (.ground i) := by
  by_cases old : C693.GroundSchema.Plus.supported i = true
  · exact inherited cut credit i old
  have oldEq : C693.GroundSchema.Plus.supported i = false := Bool.eq_false_iff.mpr old
  simp only [run,atGround,oldEq,Bool.false_eq_true,↓reduceIte]
  split
  · split
    · rfl
    · next p hp =>
      split
      · next witness found =>
        have typed : Typed (Program.ground (n := n) i) () witness.val := witness.property
        exact (C693.GroundSchema.rejects_safe _ _ refused () _ typed).elim
      · simp
  · rfl

theorem actual_added (cut credit : Nat) (i : Input s)
    (inside : F (Program.ground (n := n) i)) (ok : supported i = true)
    (old : C693.GroundSchema.Plus.supported i = false)
    (inhab : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    ∃ p, run cut credit (Program.ground (n := n) i) = .guarded i p := by
  obtain ⟨p,generated⟩ := generated i inside ok
  have noReject : (C693.GroundSchema.Plus.run (Program.ground (n := n) i)).rejects = false := by
    apply Bool.eq_false_iff.mpr
    intro refused
    obtain ⟨v,out,typed⟩ := inhab
    exact C693.GroundSchema.rejects_safe _ _ refused v out typed
  change test (Program.ground (n := n) i) = true at inside
  refine ⟨p,?_⟩
  simp only [run,atGround,old,inside,ok,generated,↓reduceIte,Bool.false_eq_true,Bool.and_self]
  split
  · rfl
  · simp [noReject]

theorem actual_principal (cut credit : Nat) (i : Input s)
    (inside : F (Program.ground (n := n) i)) (ok : supported i = true)
    (inhab : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    ∃ a ∈ (run cut credit (Program.ground (n := n) i)).plans,
      ∀ v out, Typed (Program.ground (n := n) i) v out ↔ a.Up v out := by
  cases old : C693.GroundSchema.Plus.supported i with
  | true =>
    rw [inherited cut credit i old]
    exact C693.GroundSchema.Plus.actual_principal i inside old inhab
  | false =>
    obtain ⟨p,built⟩ := actual_added cut credit i inside ok old inhab
    rw [built]
    exact ⟨_,List.mem_singleton_self _,plan_exact i p⟩

theorem actual_exact (cut credit : Nat) (i : Input s)
    (inside : F (Program.ground (n := n) i)) (ok : supported i = true)
    (v : Valuation (Program.ground (n := n) i)) (out : Computation) :
    Typed (Program.ground (n := n) i) v out ↔
      ∃ a ∈ (run cut credit (Program.ground (n := n) i)).plans, a.Up v out := by
  constructor
  · intro typed
    obtain ⟨a,inResult,meaning⟩ := actual_principal cut credit i inside ok ⟨v,out,typed⟩
    exact ⟨a,inResult,(meaning v out).mp typed⟩
  · rintro ⟨a,_,witness⟩
    exact C691.indexed_up_sound _ a v out witness

theorem rejects_sound (cut credit : Nat) (i : Program s n)
    (no : (run cut credit i).rejects = true) :
    ∀ v out, ¬ Typed i v out :=
  C693.GroundSchema.rejects_safe i _ no

end Yulang.I144.C694.Mixed
