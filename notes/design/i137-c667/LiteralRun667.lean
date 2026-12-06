import LiteralStep667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

def addPrefix (owned : List Char) (p : LiteralStep) : LiteralStep :=
  {p with owned := owned ++ p.owned}

def bodyFuel (m : Mode) : Nat → List Char → LiteralStep
  | 0, s => ⟨[],s,.budget⟩
  | n+1,s =>
    let p := literalStep m s
    if p.kind = .advance then addPrefix p.owned (bodyFuel m n p.rest)
    else p

def bodyRun (m : Mode) (s : List Char) : LiteralStep :=
  bodyFuel m (s.length+1) s

inductive Path (m : Mode) : List Char → LiteralStep → Prop where
  | finish {s p} : literalStep m s = p → p.kind ≠ .advance → Path m s p
  | advance {s p q} : literalStep m s = p → p.kind = .advance →
      Path m p.rest q → Path m s (addPrefix p.owned q)

theorem body_fuel_has_path (m : Mode) (n : Nat) (s : List Char)
    (enough : s.length < n) : Path m s (bodyFuel m n s) := by
  induction n generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases h : (literalStep m s).kind = .advance
    · have len := literal_advance_shrinks m s h
      have next : (literalStep m s).rest.length < k := by omega
      simpa only [bodyFuel,ite_eq_left h] using
        Path.advance rfl h (ih _ next)
    · simpa only [bodyFuel,ite_eq_right h] using Path.finish rfl h

theorem body_path_unique (m : Mode) (s : List Char) (p q : LiteralStep)
    (a : Path m s p) (b : Path m s q) : p = q := by
  induction a generalizing q with
  | finish pStep noAdvance =>
    cases b with
    | finish next _ => exact pStep.symm.trans next
    | advance next advance _ =>
      have e := pStep.symm.trans next
      exact False.elim (noAdvance (e ▸ advance))
  | advance step yes tail ih =>
    cases b with
    | finish next no =>
      have e := step.symm.trans next
      exact False.elim (no (e ▸ yes))
    | advance next go sub =>
      have e := step.symm.trans next
      cases e
      rw [ih _ sub]

theorem body_exact_path (m : Mode) (s : List Char) (p : LiteralStep) :
    bodyRun m s = p ↔ Path m s p := by
  constructor
  · rintro rfl
    exact body_fuel_has_path _ _ _ (by omega)
  · intro auth
    exact body_path_unique _ _ _ _ (body_fuel_has_path _ _ _ (by omega)) auth

theorem path_preserves_source (m : Mode) (s : List Char) (p : LiteralStep)
    (h : Path m s p) : p.owned ++ p.rest = s := by
  induction h with
  | finish e _ =>
    rw [← e]
    exact literal_step_partition _ _
  | advance e _ _ ih =>
    simp only [addPrefix,List.append_assoc,ih]
    rw [← e]
    exact literal_step_partition _ _

theorem body_run_raw_exact (m : Mode) (s : String) :
    encode (bodyRun m s.toList).owned ++ encode (bodyRun m s.toList).rest =
    s.toUTF8.data.toList := by
  have root : Path m s.toList (bodyRun m s.toList) :=
    (body_exact_path _ _ _).mp rfl
  have eq := congrArg encode (path_preserves_source _ _ _ root)
  rw [raw_bytes_are_encoded]
  simpa [encode] using eq

theorem code_handoff_cannot_masquerade_as_clean_termination (m : Mode) (s : List Char)
    (h : (literalStep m s).kind = .handoffCode) :
    bodyRun m s = literalStep m s := by
  apply (body_exact_path _ _ _).mpr
  apply Path.finish rfl
  rw [h]
  decide

theorem invalid_escape_cannot_masquerade_as_clean_termination (m : Mode) (s : List Char)
    (h : (literalStep m s).kind = .invalidEscape) :
    (bodyRun m s).kind ≠ .closed := by
  have e : bodyRun m s = literalStep m s := by
    apply (body_exact_path _ _ _).mpr
    exact Path.finish rfl (by rw [h]; decide)
  rw [e,h]
  decide

theorem escape_ordinary_never_budget (m : Mode) (s : List Char) :
    (escStep m s).kind ≠ .budget := by
  unfold escStep
  split
  · dsimp
    split <;> simp
  · split <;> simp

theorem format_ordinary_never_budget (s : List Char) :
    (formatStep s).kind ≠ .budget := by
  unfold formatStep
  dsimp
  split
  · simp
  · split <;> simp

theorem literal_step_never_budget (m : Mode) (s : List Char) :
    (literalStep m s).kind ≠ .budget := by
  cases s with
  | nil => simp [literalStep]
  | cons c cs =>
    by_cases q : quote c = true
    · cases a : acceptedClose m (quoteRun (c::cs)) <;> simp [literalStep,q,a]
    · simp only [literalStep,ite_eq_right q]
      by_cases b : c = '\\'
      · rw [ite_eq_left b]
        exact escape_ordinary_never_budget m cs
      · rw [ite_eq_right b]
        by_cases p : c = '%'
        · rw [ite_eq_left p]
          exact format_ordinary_never_budget cs
        · simp [p]

theorem path_never_budget (m : Mode) (s : List Char) (p : LiteralStep) (h : Path m s p) :
    p.kind ≠ .budget := by
  induction h with
  | finish eq _ => rw [← eq]; exact literal_step_never_budget _ _
  | advance _ _ _ ih => exact ih

theorem body_run_never_budget (m : Mode) (s : List Char) :
    (bodyRun m s).kind ≠ .budget :=
  path_never_budget _ _ _ ((body_exact_path _ _ _).mp rfl)

theorem body_run_native_slice (m : Mode) (s : String) :
    let p := bodyRun m s.toList
    let width := utf8Width p.owned
    s.toUTF8.data.toList.take width = encode p.owned ∧
      s.toUTF8.data.toList.drop width = encode p.rest := by
  intro p width
  have e : encode p.owned ++ encode p.rest = s.toUTF8.data.toList :=
    body_run_raw_exact m s
  have w : width = (encode p.owned).length := (encode_width _).symm
  rw [← e,w]
  simp

#print axioms body_fuel_has_path
#print axioms body_path_unique
#print axioms body_exact_path
#print axioms path_preserves_source
#print axioms body_run_raw_exact
#print axioms code_handoff_cannot_masquerade_as_clean_termination
#print axioms invalid_escape_cannot_masquerade_as_clean_termination
#print axioms escape_ordinary_never_budget
#print axioms format_ordinary_never_budget
#print axioms literal_step_never_budget
#print axioms path_never_budget
#print axioms body_run_never_budget
#print axioms body_run_native_slice

end Dots.I137.C667.Quotes
