import Fresh.ScriptCondition

/-! §3b.4, §5.2 and §5.9. A match failure skips the condition.
    The fallback may try another arm or forward the original request.
    Neither continuation of the final decision is inside the delimiter. -/
namespace Fresh.Condition.ArmGate
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects
variable {E A : Type} {n : Nat} [DecidableEq E] {ext : Signature E}

def select (hit : Bool) (r : Effects n E) (g : Expr n ext Bool)
    (body next : Expr n ext A) : Expr n ext A :=
  if hit then branch r g (fun _ => body) (fun _ => next) else next

theorem taken (hit : Bool) {r : Effects n E} {g : Expr n ext Bool}
    (valid : Tree.BoundedBy r g) {b : Bool} (path : Stack.Path (.eval g []) (.done b))
    (body next : Expr n ext A) :
    select hit r g body next = if hit && b then body else next := by
  cases hit
  · rfl
  simpa only [select,ite_true,Bool.true_and] using
    branch_result valid (Stack.run_result path) (fun _ => body) (fun _ => next)

theorem sound (hit : Bool) {r a b : Effects n E}
    {g : Expr n ext Bool} {body next : Expr n ext A}
    (valid : Tree.BoundedBy r g) (left : Tree.BoundedBy a body)
    (right : Tree.BoundedBy b next) :
    Tree.BoundedBy (residual handled r ++ a ++ b) (select hit r g body next) := by
  cases hit
  · exact Tree.allRequests_mono _ _ (fun _ h => List.mem_append_right _ h) _ right
  exact branch_row (yes := fun _ => body) (no := fun _ => next) valid left right

/-- Least uniform bound for a guarded arm whose pattern may match.
    The two continuations may themselves issue raw junction requests. -/
theorem principal (r a b u : Effects n E)
    (payload : ∀ k, Nonempty ((signature ext).Payload k)) (v : A) :
    residual handled r ++ a ++ b ⊆ u ↔
    ∀ hit (g : Expr n ext Bool) (body next : Expr n ext A),
      Tree.BoundedBy r g → Tree.BoundedBy a body → Tree.BoundedBy b next →
      Tree.BoundedBy u (select hit r g body next) := by
  constructor
  · intro sub hit g body next valid left right
    exact Tree.allRequests_mono _ _ (fun _ m => sub m) _ (sound hit valid left right)
  intro all o m
  obtain ⟨p⟩ := payload o.key
  let request : Expr n ext A := .request o p fun _ => .pure v
  rcases List.mem_append.mp m with m|tail
  · rcases List.mem_append.mp m with test|body
    · obtain ⟨mem,skip⟩ := List.mem_filter.mp test
      have hidden : ¬Capturable handled o :=
        of_decide_eq_false (by simpa only [Bool.not_eq_true'] using skip)
      let g : Expr n ext Bool := .request o p fun _ => .pure true
      have ok : Tree.BoundedBy r g := ⟨mem,fun _ => trivial⟩
      have h := all true g (.pure v) (.pure v) ok (by trivial) (by trivial)
      simp only [select,ite_true,branch,correct ok,g,run_forwarded _ _ _ _ hidden,Tree.bind] at h
      exact h.1
    have h := all true (.pure true) request (.pure v) (by trivial)
      ⟨body,fun _ => trivial⟩ (by trivial)
    simp only [select,ite_true,branch,correct (x := .pure true) (by trivial),run_pure,
      Tree.bind_pure] at h
    exact h.1
  exact (all false (.pure true) (.pure v) request (by trivial) (by trivial)
    ⟨tail,fun _ => trivial⟩).1

end Fresh.Condition.ArmGate

namespace Fresh.Effect.ScriptRows.Guard
open Yulang.SignatureRequests Fresh.Condition
variable {A : Type} {ext : Yulang.SignatureRequests.Signature Key}

theorem arm (r : CollectorCheck.Report) (s : Ops) (ok : check r s = true)
    (yes : permitted r s = true) (hit all : Bool) (bs : List Bool)
    (body next : Condition.Expr 1 ext A) :
    ArmGate.select hit (test r s (inputs s)) (choices ext all bs) body next =
      if hit && (if all then bs.all id else bs.any id) then body else next := by
  have closed : Stack.Local (choices (n := 1) ext all bs) := by
    cases all
    · exact Stack.any_local bs (fun x => .pure x) (fun _ => .ret _)
    · exact Stack.all_local bs (fun x => .pure x) (fun _ => .ret _)
  exact ArmGate.taken hit (local_bound r s ok yes closed)
    (execute (n := 0) (ext := ext) r s ok yes all bs ()).1 body next

end Fresh.Effect.ScriptRows.Guard
