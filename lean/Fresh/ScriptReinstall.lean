import Fresh.ScriptSlice

/-! §5.3. Reinstating a delimiter is a call, with its own return address.
    If its continuation cannot reach another matching send, we can put
    the suffix and the normal return arm at that call site. A bare resume
    would skip the normal return arm. -/
namespace Fresh.ScriptReinstall
open Components ScriptOrder ScriptOrigin ScriptSlice

/-- A slot already includes the visibility of this operation at the
    delimiter. Guard and arm behavior for possible hits is left general. -/
def transparent (t : Row) (s : Select) := !((slots t).any s)

theorem test (t : Row) (as : List Handler) (s : Select) :
    transparent (residual t as) s = true ↔
      ∀ p y, ScriptSlice.Present t as p y → s y.slot = false := by
  simp only [transparent,Bool.not_eq_true',List.any_eq_false,ScriptSlice.exact,Bool.not_eq_true]
  constructor
  · exact fun h p y m => h _ ⟨p,y,m,rfl⟩
  · rintro h _ ⟨p,y,m,rfl⟩
    exact h p y m

abbrev Trace := List Nat
abbrev Respond := Nat → Trace → Trace → Prop

/-- Observe the outward requests on a normally terminating path.
    A matched arm may resume zero, one, or several times or forward. -/
inductive Run (s : Select) (respond : Respond) (value : Trace) : Trace → Trace → Prop where
  | finish : Run s respond value [] value
  | pass (h : s i = false) (rest : Run s respond value xs ys) :
      Run s respond value (i::xs) (i::ys)
  | matchOp (h : s i = true) (arm : respond i xs ys) :
      Run s respond value (i::xs) ys

theorem forward (s : Select) (respond : Respond) (value xs ys : Trace)
    (none : ∀ i ∈ xs, s i = false) :
    Run s respond value xs ys ↔ ys = xs ++ value := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .finish
  | cons i xs ih =>
    obtain ⟨miss,rest⟩ := List.forall_mem_cons.mp none
    constructor
    · intro h
      cases h with
      | pass _ run => rw [(ih _ rest).mp run]; rfl
      | matchOp yes => rw [miss] at yes; contradiction
    · rintro rfl
      exact .pass miss ((ih _ rest).mpr rfl)

/-- No path independence assumption is needed. Even an overapproximate
    row suffices if each send in the resumed trace has a remaining site. -/
theorem summarize (t : Row) (as : List Handler) (s : Select) (respond : Respond)
    (value xs ys : Trace) (safe : transparent (residual t as) s = true)
    (covered : ∀ i ∈ xs, ∃ p y, ScriptSlice.Present t as p y ∧ y.slot = i) :
    Run s respond value xs ys ↔ ys = xs ++ value := by
  apply forward
  intro i mem
  obtain ⟨p,y,h,rfl⟩ := covered i mem
  exact (test t as s).mp safe p y h

/-- Use the two synthetic instructions 0 and 1, one per component.
    The surrounding frame may merge slots using its normal projection. -/
def join (x y : Row) (f : Nat → Nat → Nat) :=
  Row.frame [(0,1)] [0,1] f (fun i => if i = 0 then x else y)

theorem first (x y f p z) : At (join x y f) (0::p) z ↔
    ∃ w, At x p w ∧ z = w.rename (f 0) := by
  simp [join,At]

theorem last (x y f p z) : At (join x y f) (1::p) z ↔
    ∃ w, At y p w ∧ z = w.rename (f 1) := by
  simp [join,At]

theorem linear (i j : Nat) : Strict [(0,1)] i j ↔ i = 0 ∧ j = 1 := by
  constructor
  · rintro ⟨k,m,p⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    refine ⟨rfl,?_⟩
    induction p with
    | refl => rfl
    | next _ edge ih =>
      rw [ih] at edge
      simp at edge
  · rintro ⟨rfl,rfl⟩
    exact ⟨1,.head _,.refl⟩

theorem sequence (x y f b i j p q) :
    Earlier (join x y f) b (i::p) (j::q) ↔
    (i = 0 ∧ j = 1) ∨ (i = j ∧ Earlier (if j = 0 then x else y) b p q) := by
  simp only [join,Earlier,linear]

private theorem dedup (xs : List Nat) : xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => exact Nat.le_refl _
  | _::rest =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (dedup _) (List.length_filter_le ..))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem width (x y f) :
    (slots (join x y f)).length ≤ (slots x).length + (slots y).length := by
  rw [join,slots]
  refine Nat.le_trans (dedup _) ?_
  simp

theorem follows (x y f b i p q) :
    Earlier (join x y f) b (i::p) (i::q) ↔ Earlier (if i = 0 then x else y) b p q := by
  rw [sequence]
  have ne : ¬ (i = 0 ∧ i = 1) := by rintro ⟨rfl,h⟩; contradiction
  exact ⟨fun h => h.elim (fun m => False.elim (ne m)) And.right, fun h => .inr ⟨rfl,h⟩⟩

end Fresh.ScriptReinstall
