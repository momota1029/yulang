import Fresh.EffectShallowSafety

/-! A matched Source call in the higher-order event machine. The
    resumption of this call produces ordinary traces. Its embedding
    commutes with the shallow step for every interpretation of the
    extra constructor, since no such constructor occurs in that tail. -/
namespace Fresh.Effect.Shallow
open Twice (Fn)
open Twice.Events (lift issue)
open Route (Event cover)
variable {n h : Nat} {α : Type}

abbrev Handler (n h : Nat) (α : Type) :=
  Fn n → (Fn n → Event n h α) → Event n h α

def applyArm : Route.Action n h α (Handler n h α) := id

abbrev Escape (n h : Nat) (α : Type) :=
  Mark h → Fn n → (Fn n → Event n h α) → Trace n α

def project (escape : Escape n h α) : Event n h α → Trace n α
  | .ret x => .ret x
  | .ask o x k => .ask o x fun i => project escape (k i)
  | .invoke o f k => escape o f k

theorem project_lift (escape : Escape n h α) (x : Trace n α) :
    project escape (lift x) = x := by
  induction x with
  | ret => rfl
  | ask _ _ _ ih => simp only [lift,project,ih]

abbrev ClosedArm (n : Nat) (α : Type) :=
  Fn n → (Fn n → Trace n α) → Trace n α

def embed (escape : Escape n h α) (arm : ClosedArm n α) : Handler n h α :=
  fun f k => lift (arm f fun g => project escape (k g))

theorem match_issue (o : Mark h) (escape : Escape n h α) (arm : ClosedArm n α)
    (make : Trace n (Fn n)) (k : Fn n → Trace n α) :
    cover applyArm ⟨o,.shallow,embed escape arm⟩ (issue o (fun g => lift (k g)) make) =
      lift (make.bind fun f => arm f k) := by
  induction make with
  | ret => simp only [issue,cover,ite_true,applyArm,id,embed,project_lift,Trace.bind]
  | ask _ _ _ ih => simp only [issue,cover,ih,Trace.bind,lift]

namespace Binary
variable (p : Binary) (s : Layout (plan p).sites n)
include s

def emit (o : Mark h) : Event n h Nat :=
  let sk := inner p.rest (left (left s))
  issue o (fun g => lift (p.rest.lower.reference sk root
    (Env.empty.put (a := EndoShape) (.ret g)))) (p.make.lower.reference (left (right s)) root Env.empty)

def arm : ClosedArm n Nat :=
  let sb := inner p.body (inner (wrap p.body) (right (right s)))
  fun f k => p.body.lower.reference sb root
    ((Env.empty.put (a := EndoShape) (.ret f)).put (a := K .atom) (.ret k))

theorem caught (o : Mark h) (escape : Escape n h Nat) :
    cover applyArm ⟨o,.shallow,embed escape (arm p s)⟩ (emit p s o) =
      lift (run p s root Env.empty) := by
  exact match_issue o escape (arm p s)
    (p.make.lower.reference (left (right s)) root Env.empty)
    (fun g => p.rest.lower.reference (inner p.rest (left (left s))) root
      (Env.empty.put (a := EndoShape) (.ret g)))

end Binary
end Fresh.Effect.Shallow
