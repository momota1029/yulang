import Fresh.EffectArgsPattern

/-! Packing is separate from evaluation. The only implicit argument
    is a single empty leading record in a nonempty C-style call. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args
variable {A B : Type}

inductive Arg (A : Type) where
  | pos (value : A)
  | named (label : Nat) (value : A)
  deriving DecidableEq, Repr

def Arg.value : Arg A → A
  | .pos a | .named _ a => a

def Arg.map (f : A → B) : Arg A → Arg B
  | .pos a => .pos (f a)
  | .named x a => .named x (f a)

def names (xs : List (Arg A)) := xs.filterMap fun
  | .named l v => some (l,v)
  | .pos _ => none

def positions (xs : List (Arg A)) := xs.filterMap fun
  | .pos v => some v
  | .named _ _ => none

inductive Call (A : Type) where
  | c (args : List (Arg A))
  | direct (args : List A)
  deriving DecidableEq, Repr

structure Pack (A : Type) where
  record : Option (List (Nat × A))
  rest : List A
  deriving DecidableEq, Repr

/-- The first fact concerns the formal parameter. The second concerns
    the first positional argument. Unknown facts are kept distinct. -/
def insertEmpty : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some true => some false
  | some true, some false => some true
  | _, _ => none

def Possible (q : Option Bool) (b : Bool) := q = none ∨ q = some b

theorem insert_exact (h r : Option Bool) (b : Bool) :
    insertEmpty h r = some b ↔
      ∀ a x : Bool, Possible h a → Possible r x → (a && !x) = b := by
  simp only [Possible,Bool.forall_bool]
  cases h with
  | none => cases r with
    | none => cases b <;> decide
    | some x => cases x <;> cases b <;> decide
  | some a =>
    cases a <;> cases r with
    | none => cases b <;> decide
    | some x => cases x <;> cases b <;> decide

theorem wait_exact (h r : Option Bool) :
    insertEmpty h r = none ↔
      (∃ a x : Bool, Possible h a ∧ Possible r x ∧ (a && !x) = true) ∧
      (∃ a x : Bool, Possible h a ∧ Possible r x ∧ (a && !x) = false) := by
  simp only [Possible,Bool.exists_bool]
  cases h with
  | none => cases r with
    | none => decide
    | some x => cases x <;> decide
  | some a =>
    cases a <;> cases r with
    | none => decide
    | some x => cases x <;> decide

def Refines (later now : Option Bool) := ∀ b, now = some b → later = some b

theorem stable {h r h' r' b} (lh : Refines h' h) (lr : Refines r' r)
    (ok : insertEmpty h r = some b) : insertEmpty h' r' = some b := by
  have sub {x y} (step : Refines y x) {a} (p : Possible y a) : Possible x a := by
    cases x with
    | none => exact .inl rfl
    | some b => rw [Possible,step b rfl] at p; simp_all [Possible]
  exact (insert_exact ..).mpr fun a x pa px => (insert_exact ..).mp ok a x (sub lh pa) (sub lr px)

def group (head : Option Bool) (kind : A → Option Bool) (xs : List (Arg A)) : Option (Pack A) :=
    match names xs, positions xs with
    | [], [] => some ⟨none,[]⟩
    | [], v :: more => (insertEmpty head (kind v)).map fun b =>
        ⟨if b then some [] else none,v :: more⟩
    | p :: ps, rest => some ⟨some (p :: ps),rest⟩

def pack (unit : A) (head : Option Bool) (kind : A → Option Bool) : Call A → Option (Pack A)
  | .direct xs => some ⟨none,xs⟩
  | .c [] => some ⟨none,[unit]⟩
  | .c (a :: xs) => group head kind (a :: xs)

theorem named_first (head kind) (xs : List (Arg A)) (h : names xs ≠ []) :
    group head kind xs = some ⟨some (names xs),positions xs⟩ := by
  rw [group]
  cases e : names xs with
  | nil => contradiction
  | cons => rfl

theorem positional (head kind) (v : A) (xs : List A) :
    group head kind ((v :: xs).map Arg.pos) =
    (insertEmpty head (kind v)).map fun b => ⟨if b then some [] else none,v :: xs⟩ := by
  have h : names (xs.map Arg.pos) = [] ∧ positions (xs.map Arg.pos) = xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a as ih =>
      change names (as.map Arg.pos) = [] ∧ a :: positions (as.map Arg.pos) = a :: as
      rw [ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  have hn : names ((v :: xs).map Arg.pos) = [] := h.1
  have hp : positions ((v :: xs).map Arg.pos) = v :: xs := congrArg (v :: ·) h.2
  rw [group,hn,hp]

theorem pack_stable {head later : Option Bool} {kind kind' : A → Option Bool}
    (hh : Refines later head) (hk : ∀ x, Refines (kind' x) (kind x))
    {u xs p} (h : pack u head kind xs = some p) : pack u later kind' xs = some p := by
  cases xs with
  | direct => exact h
  | c args =>
    cases args with
    | nil => exact h
    | cons a args =>
      simp only [pack,group] at h ⊢
      cases he : names (a :: args) <;> cases pe : positions (a :: args) <;> simp only [he,pe] at h <;> try exact h
      obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨b,stable hh (hk _) e,rfl⟩

end Fresh.Effect.Branch.Regular.Nested.Args
