import Std

/-! §3b.6. Each alternative can supply different bindings. Commit
    before entering the guard, even if it rejects the whole arm. -/
namespace Fresh.PatternChoice

variable {S V R : Type}
abbrev Test (S V : Type) := S → Option V

def first (s : S) : List (Test S V) → Option V
  | [] => none
  | p::ps => match p s with
    | none => first s ps
    | some v => some v

def arm (s : S) (ps : List (Test S V)) (guard : V → Bool) (body : V → R)
    (next : R) : R :=
  match first s ps with
  | some v => if guard v then body v else next
  | none => next

theorem commits (s : S) (pre post : List (Test S V)) (p : Test S V)
    (guard : V → Bool) (body : V → R) (next : R) (v : V)
    (miss : ∀ q ∈ pre, q s = none) (hit : p s = some v) :
    arm s (pre ++ p::post) guard body next = if guard v then body v else next := by
  induction pre with
  | nil => simp [arm,first,hit]
  | cons q qs ih =>
    have bad := miss q (by simp)
    simpa [arm,first,bad] using ih (fun x m => miss x (by simp [m]))

theorem matched (s : S) (ps : List (Test S V)) :
    (first s ps).isSome = ps.any (fun p => (p s).isSome) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases e : p s <;> simp only [first,e,List.any_cons,ih] <;> rfl

/-- When every alternative binds the same subject, a disjunction of
    scalar tests needs only one copy of the guard and the arm body. -/
theorem shared (s : S) (ps : List (S → Bool)) (guard : S → Bool)
    (body : S → R) (next : R) :
    arm s (ps.map fun p x => if p x then some x else none) guard body next =
      if ps.any (fun p => p s) && guard s then body s else next := by
  induction ps with
  | nil => simp [arm,first]
  | cons p ps ih =>
    cases e : p s
    · simpa only [arm,first,List.map_cons,List.any_cons,e,Bool.false_or,Bool.false_eq_true,ite_false] using ih
    · simp only [arm,first,List.map_cons,List.any_cons,e,Bool.true_or,Bool.true_and,ite_true]

def count (s : S) : List (Test S V) → Nat
  | [] => 0
  | p::ps => match p s with
    | none => count s ps + 1
    | some _ => 1

theorem bound (s : S) (ps : List (Test S V)) : count s ps ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => cases e : p s <;> simp [count,e,ih]
end Fresh.PatternChoice
