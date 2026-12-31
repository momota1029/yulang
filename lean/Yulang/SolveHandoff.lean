import Std

/-!
# Reusing a structural plan across a receiver decision

A plan computes the closure of ordered shape equations, then checks that
it covers all requested queries. The result of a support test is *not* an
input of the next judgment. The latter can still reject or remain stuck.
-/
namespace Yulang.UnifiedInference.SolveHandoff

variable {Seed Model Answer Query : Type}

def plan (close : Seed → Option Model) (covers : Model → Query → Prop)
    [∀ m q, Decidable (covers m q)] (s : Seed) (q : Query) : Option Model :=
  (close s).filter fun m => decide (covers m q)

theorem handoff (close : Seed → Option Model) (covers : Model → Query → Prop)
    [∀ m q, Decidable (covers m q)] (finish : Option Model → Answer)
    {s t : Seed} {q r : Query} {m : Model} (same : t = s)
    (weaker : ∀ a, covers a q → covers a r)
    (saved : plan close covers s q = some m) :
    finish (plan close covers t r) = finish (some m) := by
  subst t
  unfold plan at *
  simp at saved
  apply congrArg finish
  simp [saved.1, weaker _ saved.2]

/-- The cut either terminates or returns a continuation that can inspect
    the original prefix. A prepared model takes precedence in the cut. -/
def runCut (cut : Option Model → Sum Answer (Option Model → Answer))
    (ready : Option Model) (build : Unit → Option Model) : Answer :=
  let p := build ()
  match cut (ready.or p) with
  | .inl a => a
  | .inr k => k p

def delayed (cut : Option Model → Sum Answer (Option Model → Answer))
    (ready : Option Model) (build : Unit → Option Model) : Answer :=
  match ready with
  | none => runCut cut none build
  | some m =>
    match cut (some m) with
    | .inl a => a
    | .inr k => k (build ())

theorem delayed_exact (cut : Option Model → Sum Answer (Option Model → Answer))
    (ready : Option Model) (build : Unit → Option Model) :
    delayed cut ready build = runCut cut ready build := by
  cases ready <;> rfl

end Yulang.UnifiedInference.SolveHandoff
