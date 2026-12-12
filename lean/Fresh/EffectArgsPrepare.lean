import Fresh.EffectArgsCall

/-! A call whose first formal is a record pattern. The profile
    supplies facts about the argument expressions, including spreads.
    Keep a suspended check separate from a shape mismatch. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args

inductive Stage (A : Type) where
  | wait
  | fail
  | ready (value : A)

inductive View (A : Type) where
  | unknown
  | other
  | record (shape : Shape A)

variable {A B : Type} {n k : Nat}

def Stage.bind (f : A → Stage B) : Stage A → Stage B
  | .wait => .wait
  | .fail => .fail
  | .ready a => f a

theorem Stage.bound (s : Stage A) (f : A → Stage B) (v : B) :
    s.bind f = .ready v ↔ ∃ a, s = .ready a ∧ f a = .ready v := by
  cases s <;> simp [bind]

def View.kind : View A → Option Bool
  | .unknown => none
  | .other => some false
  | .record _ => some true

/-- A field omitted by an open width type has unknown presence.
    An exact literal or a spread can instead supply its precise shape. -/
def inspect (ns : Nodes n k) (tail : Ref k → Nat → Ref k) (a : Ref k) : View (Ref k) :=
  match layout ns a with
  | .record fs => .record (.row fun x => match fields fs x with
    | some b => .required b
    | none => .optional (tail a x))
  | .var | .bottom | .top => .unknown
  | .base _ | .arrow .. | .pair .. | .variant .. => .other

structure Input (A : Type) where
  src : Shape A
  rest : List A

def takeRecord (view : A → View A) : Pack A → Stage (Input A)
  | ⟨some ps,xs⟩ => .ready ⟨.fixed (fields ps),xs⟩
  | ⟨none,[]⟩ => .fail
  | ⟨none,v :: xs⟩ =>
    match view v with
    | .unknown => .wait
    | .other => .fail
    | .record d => .ready ⟨d,xs⟩

/-- The unit argument of f() cannot match a record pattern. -/
def prepare (ps : Pattern A) (view : A → View A) (call : Call A) : Stage (Input A) :=
  match call with
  | .c [] => .fail
  | .c (a :: xs) =>
    match group (some (Pattern.optional ps)) (fun x => (view x).kind) (a :: xs) with
    | none => .wait
    | some p => takeRecord view p
  | .direct xs => takeRecord view ⟨none,xs⟩

theorem named (ps : Pattern A) (view) (xs : List (Arg A)) (h : names xs ≠ []) :
    prepare ps view (.c xs) = .ready ⟨.fixed (fields (names xs)),positions xs⟩ := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a xs => rw [prepare,named_first _ _ _ h]; rfl

theorem by_position (ps : Pattern A) (view) (a : A) (xs : List A) :
    prepare ps view (.c ((a :: xs).map Arg.pos)) =
      match view a with
      | .record d => .ready ⟨d,xs⟩
      | .other => if Pattern.optional ps then .ready ⟨.fixed empty,a :: xs⟩ else .fail
      | .unknown => .wait := by
  rw [List.map_cons,prepare,← List.map_cons,positional]
  cases h : view a <;> cases Pattern.optional ps <;> simp [View.kind,insertEmpty,takeRecord,h,fields]

theorem no_retry (ps : Pattern A) (view) (a : A) (xs : List A) (d)
    (h : view a = View.record d) :
    prepare ps view (.c ((a :: xs).map Arg.pos)) = prepare ps view (.direct (a :: xs)) := by
  rw [by_position,h,prepare,takeRecord,h]

theorem deferred (ps : Pattern A) (view) (a : A) (xs : List A) (h : view a = View.unknown) :
    prepare ps view (.c ((a :: xs).map Arg.pos)) = .wait := by
  rw [by_position,h]

end Fresh.Effect.Branch.Regular.Nested.Args
