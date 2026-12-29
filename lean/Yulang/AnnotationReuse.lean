/-! Reuse of written annotations during specialization. A key resolves in
the declaring context. Checking the value, updating the running state and
producing diagnostics are separate operations at each use. -/
namespace Yulang.AnnotationReuse

variable {Decl Key Input Plan State Leaf : Type}

/-- A named record contributes one sequence of leaves per declared field.
The caller may already have written any number of leaves (e.g. for a hole). -/
def appendFields (prior : List Leaf) (fields : List (List Leaf)) :=
  fields.foldl (· ++ ·) prior

private theorem append_eq (prior : List Leaf) (fields : List (List Leaf)) :
    appendFields prior fields = prior ++ fields.flatten := by
  induction fields generalizing prior with
  | nil => simp [appendFields]
  | cons x xs ih =>
    change appendFields (prior ++ x) xs = _
    rw [ih, List.flatten_cons, List.append_assoc]

/-- Only the suffix of a successful expansion is stored. Its replay at
a different offset agrees with visiting the same fields in order. -/
theorem replay_fields (first next : List Leaf) (fields : List (List Leaf)) :
    next ++ (appendFields first fields).drop first.length = appendFields next fields := by
  simp [append_eq]

inductive Action (Decl Key Input : Type) where
  | change (decl : Decl)
  | visit (key : Key) (input : Input)

variable (resolve : Decl → Key → Option Plan)
  (check : State → Decl → Key → Input → Option Plan → State)

/-- State may include the complete trace of results or failures. -/
def direct (d : Decl) (s : State) : List (Action Decl Key Input) → State
  | [] => s
  | .change d' :: rest => direct d' s rest
  | .visit k x :: rest => direct d (check s d k x (resolve d k)) rest

variable [DecidableEq Key]

private def remember (table : Key → Option Plan) (k : Key) (answer : Option Plan) :
    Key → Option Plan :=
  match answer with
  | none => table
  | some p => fun j => if j = k then some p else table j

/-- A miss can leave resolution to the ordinary checker. The table
retains only successful resolutions in the current declaration interval. -/
def shared (d : Decl) (table : Key → Option Plan) (s : State) :
    List (Action Decl Key Input) → State
  | [] => s
  | .change d' :: rest => shared d' (fun _ => none) s rest
  | .visit k x :: rest =>
    let answer := table k <|> resolve d k
    shared d (remember table k answer) (check s d k x answer) rest

private theorem valid (d : Decl) (table : Key → Option Plan) (s : State)
    (steps : List (Action Decl Key Input))
    (h : ∀ k p, table k = some p → resolve d k = some p) :
    shared resolve check d table s steps = direct resolve check d s steps := by
  induction steps generalizing d table s with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | change d' =>
      apply ih
      simp
    | visit k x =>
      have same : (table k <|> resolve d k) = resolve d k := by
        cases found : table k with
        | none => rfl
        | some p => rw [h k p found]; rfl
      simp only [shared, direct, same]
      apply ih
      intro j p hj
      cases found : resolve d k with
      | none =>
        rw [found] at hj
        exact h j p hj
      | some q =>
        by_cases e : j = k
        · subst j
          simpa [remember, found] using hj
        · apply h
          simpa [remember, found, e] using hj

/-- The same key may denote unrelated plans on opposite sides of a
declaration change. The value and check state can differ at every visit. -/
theorem shared_eq_direct (d : Decl) (s : State) (steps : List (Action Decl Key Input)) :
    shared resolve check d (fun _ => none) s steps = direct resolve check d s steps :=
  valid resolve check d _ s steps (by simp)

end Yulang.AnnotationReuse
