/-! Project a pure right-nested conditional onto fields and share its guards. -/
namespace SelectionJoins

variable {K A S V : Type}

-- K identifies a row of operands. Each field projects one operand per row.
inductive Expr (A : Type) where
  | leaf (a : A)
  | select (guard : Nat) (yes no : Expr A)

def project (rows : List (Nat × K)) (fallback : K) (field : K → A) : Expr A :=
  rows.foldr (fun (g, k) tail => .select g (.leaf (field k)) tail) (.leaf (field fallback))

variable (test : Nat → S → Option Bool) (read : A → S → Option V)

def eval (s : S) : Expr A → Option V
  | .leaf a => read a s
  | .select g yes no =>
    match test g s with
    | none => none
    | some true => eval s yes
    | some false => eval s no

-- Stop at the first true guard. Only a false guard evaluates the suffix.
def choose (fallback : K) (s : S) : List (Nat × K) → Option K
  | [] => some fallback
  | (g, k) :: rows =>
    match test g s with
    | none => none
    | some true => some k
    | some false => choose fallback s rows

theorem project_exact (rows : List (Nat × K)) (fallback : K) (field : K → A) (s : S) :
    eval test read s (project rows fallback field) =
      (choose test fallback s rows).bind (fun k => read (field k) s) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨g, k⟩ := row
    rw [choose]
    simp only [project, List.foldr_cons, eval]
    cases test g s with
    | none => rfl
    | some b => cases b with
      | true => rfl
      | false => exact ih

variable (write : Nat → V → S → S)

-- The input of a later field may be an earlier output. Retain the written
-- prefix on failure, including any first-write log carried by S.
def run (get : (K → A) → S → Option V) : List (K → A) → Nat → S → Bool × S
  | [], _, s => (true, s)
  | f :: fs, i, s =>
    match get f s with
    | none => (false, s)
    | some v => run get fs (i + 1) (write i v s)

theorem share_exact (first : Nat) (rows : List (Nat × K)) (fallback : K)
    (before : ∀ row ∈ rows, row.1 < first)
    (stable : ∀ i g, first ≤ i → g < first → ∀ v s, test g (write i v s) = test g s)
    (fields : List (K → A)) (s : S) :
    run write (fun f t => eval test read t (project rows fallback f)) fields first s =
      (let key := choose test fallback s rows
       run write (fun f t => key.bind (fun k => read (f k) t)) fields first s) := by
  suffices ∀ (i : Nat) (t : S), first ≤ i →
      (∀ g, g < first → test g t = test g s) →
      run write (fun f u => eval test read u (project rows fallback f)) fields i t =
        run write (fun f u => (choose test fallback s rows).bind (fun k => read (f k) u))
          fields i t from this first s (Nat.le_refl _) (fun _ _ => rfl)
  induction fields with
  | nil => intros; rfl
  | cons f fs ih =>
    intro i t after same
    have unchanged : choose test fallback t rows = choose test fallback s rows := by
      clear ih
      induction rows with
      | nil => rfl
      | cons row rows rest =>
        obtain ⟨g, k⟩ := row
        rw [choose, choose, same g (before (g, k) (.head _)),
          rest (fun r hr => before r (.tail _ hr))]
    rw [run, run, project_exact, unchanged]
    split
    · rfl
    · exact ih (i + 1) _ (Nat.le.step after) fun g hg =>
        (stable i g after hg _ _).trans (same g hg)

#print axioms project_exact
#print axioms share_exact
end SelectionJoins
