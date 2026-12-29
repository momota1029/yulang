import Yulang.RegisterCalls

/-! Consecutive row numbers admit a shifted or reversed view.
    A successful gather from arbitrary row numbers keeps their order. -/
namespace ShiftedIndices
open Yulang.RegisterCalls

def span (first : Int) (n : Nat) := (List.range n).map fun i : Nat => first + i

theorem forward (first offset : Int) (n : Nat) :
    (span first n).map (· + offset) = span (first + offset) n := by
  apply translated_range
  intro i _
  omega

theorem backward (first pivot : Int) (n : Nat) :
    (span first n).map (pivot - ·) =
      (span (pivot - first - n + 1) n).reverse := by
  apply List.ext_getElem
  · simp [span]
  · intro i h _
    simp [span] at h
    simp [span, List.getElem_reverse]
    omega

theorem bounds (first pivot len : Int) (n i : Nat)
    (present : i < n) (low : 0 ≤ pivot - first - n + 1)
    (high : pivot - first < len) :
    0 ≤ pivot - (first + i) ∧ pivot - (first + i) < len := by
  omega

theorem paired {α β γ : Type} (left right : Int → Int)
    (x : Int → Option α) (y : Int → Option β)
    (indices : List Int) (rows : List (α × β))
    (update : γ → Int × (α × β) → γ) (seed : γ)
    (ok : indices.mapM (fun i => Prod.mk <$> x (left i) <*> y (right i)) = some rows) :
    indices.foldlM (fun s i => do
      let row ← Prod.mk <$> x (left i) <*> y (right i)
      pure (update s (i, row))) seed = some ((indices.zip rows).foldl update seed) := by
  apply gathered_fold (fun i => Prod.mk <$> x (left i) <*> y (right i)) _ update _ _ _ _ ok
  intro s i row h
  simp only [h, Option.bind_eq_bind, Option.bind_some]

-- The rest of a row can still fail. Only the successfully
-- evaluated check, whose result has no other user, is redundant.
theorem checked_only {α β γ : Type} (position : α → Option β)
    (step : γ → α → Option γ) (rows : List α) (seed : γ)
    (ok : ∀ i ∈ rows, ∃ j, position i = some j) :
    rows.foldlM (fun s i => position i >>= fun _ => step s i) seed =
    rows.foldlM step seed := by
  induction rows generalizing seed with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨_, h⟩ := ok i (by simp)
    simp only [List.foldlM_cons, h]
    cases step seed i with
    | none => rfl
    | some s => exact ih s fun a mem => ok a (List.mem_cons_of_mem i mem)

#print axioms checked_only
#print axioms forward
#print axioms backward
#print axioms bounds
#print axioms paired
end ShiftedIndices
