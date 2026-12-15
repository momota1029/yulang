import Yulang.UnifiedInference

/-!
§3.1. A strict comparison consumes the two operands of the existing strict
pair, then computes a Bool without emitting requests. String and Bool are
separate Lean types here. The core's single atom does not distinguish them.
-/

namespace Yulang.UnifiedInference.StringOrder

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)
open InfiniteRowHygiene (BoundedBy)

inductive Direction where
  | less
  | greater

def test (d : Direction) (x y : String) : Bool :=
  match d with
  | .less => decide (x < y)
  | .greater => decide (y < x)

/-- Lexicographic comparison of the unmodified sequences of Unicode scalars. -/
theorem scalars (d : Direction) (x y : String) :
    test d x y = true ↔ match d with
      | .less => x.toList < y.toList
      | .greater => y.toList < x.toList := by
  cases d <;> simp [test, String.lt_iff]

variable {n : Nat} {Key α : Type} {Γ : List Shape}

private theorem bind_assoc (action : Computation n Key String String A)
    (first : A → Computation n Key String String B)
    (last : B → Computation n Key String String C) :
    (action.bind first).bind last = action.bind (fun value => (first value).bind last) := by
  induction action with
  | pure value => rfl
  | request occurrence payload resume ih =>
      exact congrArg (Computation.request occurrence payload) (funext ih)

private theorem pure_post {s : Shape} (out : CoreComp n Key)
    (tree : Tree n Key String s) (f : Value n Key String s → A)
    (safe : ∀ depth, SafePrefix out depth tree) :
    BoundedBy out.2 (tree.bind fun x => .pure (f x)) := by
  induction tree with
  | pure value => trivial
  | request mark arg k ih =>
      exact ⟨(safe 1).1, fun v => ih v (fun d => (safe (d+1)).2 v)⟩

variable [DecidableEq Key] (d : Direction)
    (left right : Expr n Key String Γ .atom)
    (env : Env (Tree n Key String) Γ)

def run : Computation n Key String String Bool :=
  (eval env left).bind fun x => (eval env right).bind fun y => .pure (test d x y)

/-- Exact equality of trees preserves order, payloads and every resumption. -/
theorem lowering :
    run d left right env =
      (eval env (.pair left right)).bind fun p => .pure (test d p.1 p.2) := by
  simp only [run, eval, bind_assoc, Computation.bind]

theorem sound (ctx : SchemeEnv Key (Fin n) α)
    (ρ : α → CoreComp n Key) (out : CoreComp n Key)
    (ok : Instance (infer ctx (.last (.pair left right))) ρ out)
    (inputs : EnvRel ctx ρ env) :
    (∀ depth, SafePrefix out depth (eval env (.pair left right))) ∧
      BoundedBy out.2 (run d left right env) := by
  have safe := fun depth =>
    UnifiedInference.sound ctx (.last (.pair left right)) ρ out env depth ok inputs
  refine ⟨safe, ?_⟩
  rw [lowering]
  exact pure_post out (eval env (.pair left right)) (fun p => test d p.1 p.2) safe

end Yulang.UnifiedInference.StringOrder
