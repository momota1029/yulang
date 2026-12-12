import Fresh.NominalInput

/-! Elimination of a nominal sum. Coverage depends on the declaration.
    The arm bodies see the joined parameters, even when several tags
    carry values of the same parameter. -/
namespace Fresh.Effect.Branch.Nominal
variable {n : Nat}

structure Source (n : Nat) where
  decl : Decl
  subject : Subject n
  rows : Rows n

def absent {α : Type} (i : Nat) (xs : List (Nat × α)) :=
  xs.all fun p => decide (p.1 ≠ i)

theorem absent_exact {α : Type} (i) (xs : List (Nat × α)) :
    absent i xs = true ↔ ∀ a, (i,a) ∉ xs := by
  simp only [absent,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h a m; exact h _ m rfl
  · rintro h ⟨j,a⟩ m rfl; exact h a m

def check (d : Decl) (a : Info n) (r : Arm (Body n)) : Option (Summary n) :=
  match r.body with
  | .ignore x => x.infer {}
  | .read x => do
    let i ← param d r.key
    if absent i a.functions then x.infer {vars := [need a.values i]} else none
  | .call x => do
    let i ← param d r.key
    if absent i a.values then (x.infer {}).map (·.keep (a.calls i)) else none

inductive Check (d : Decl) (a : Info n) : Arm (Body n) → Summary n → Prop where
  | ignore {k} {x : Term n} {s} : x.Typing {} s → Check d a ⟨k,.ignore x⟩ s
  | read {k i} {x : Term n} {s} : d.field k = some (some i) →
      (∀ t, (i,t) ∉ a.functions) → x.Typing {vars := [need a.values i]} s →
      Check d a ⟨k,.read x⟩ s
  | call {k i} {x : Term n} {s} : d.field k = some (some i) →
      (∀ t, (i,t) ∉ a.values) → x.Typing {} s → Check d a ⟨k,.call x⟩ (s.keep (a.calls i))

theorem check_exact (d : Decl) (a : Info n) (r s) : check d a r = some s ↔ Check d a r s := by
  constructor
  · obtain ⟨k,b⟩ := r
    cases b with
    | ignore x => exact fun h => .ignore ((x.exact ..).mp h)
    | read x =>
      intro h
      obtain ⟨i,e,t⟩ := Option.bind_eq_some_iff.mp h
      split at t
      · exact .read ((param_exact ..).mp e) ((absent_exact ..).mp (by assumption)) ((x.exact ..).mp t)
      · contradiction
    | call x =>
      intro h
      obtain ⟨i,e,t⟩ := Option.bind_eq_some_iff.mp h
      split at t
      · obtain ⟨_,ty,rfl⟩ := Option.map_eq_some_iff.mp t
        exact .call ((param_exact ..).mp e) ((absent_exact ..).mp (by assumption)) ((x.exact ..).mp ty)
      · contradiction
  · intro h
    cases h with
    | ignore t => exact (Term.exact ..).mpr t
    | read k no t | call k no t =>
      simp [check,(param_exact ..).mpr k,(absent_exact ..).mpr no,(Term.exact ..).mpr t]

def arms (d : Decl) (a : Info n) : Rows n → Option (Summary n)
  | [] => some .empty
  | r::rs => do return (← check d a r).merge (← arms d a rs)

inductive Arms (d : Decl) (a : Info n) : Rows n → Summary n → Prop where
  | nil : Arms d a [] .empty
  | cons {r rs h t} : Check d a r h → Arms d a rs t → Arms d a (r::rs) (h.merge t)

theorem arms_exact (d : Decl) (a : Info n) (rs s) : arms d a rs = some s ↔ Arms d a rs s := by
  constructor
  · induction rs generalizing s with
    | nil => intro h; cases h; exact .nil
    | cons r rs ih =>
      simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,check_exact]
      rintro ⟨_,head,_,tail,e⟩
      cases e
      exact .cons head (ih _ tail)
  · intro h
    induction h with
    | nil => rfl
    | cons t _ ih => simp [arms,(check_exact ..).mpr t,ih]

def Info.result (a : Info n) (b : Summary n) : Summary n := ⟨b.vals,a.row ++ b.row⟩

def Source.Typing (x : Source n) (s : Summary n) :=
  x.decl.Valid ∧ Covers x.decl x.rows ∧ ∃ u a b,
    Gather x.decl x.rows u ∧ Build x.decl u x.subject a ∧ Arms x.decl a x.rows b ∧ s = a.result b

def Source.infer (x : Source n) : Option (Summary n) := do
  guard (x.decl.valid && covers x.decl x.rows)
  let u ← gather x.decl x.rows
  let a ← x.subject.infer x.decl u
  return a.result (← arms x.decl a x.rows)

theorem exact (x : Source n) (s) : x.infer = some s ↔ x.Typing s := by
  simp only [Source.infer,Source.Typing,guard]
  split
  next yes =>
    simp only [Bool.and_eq_true,Decl.valid_exact,covers_exact] at yes
    rw [and_iff_right yes.1,and_iff_right yes.2]
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some,Option.bind_eq_some_iff,gather_exact,
      input_exact,arms_exact]
    constructor
    · rintro ⟨_,g,_,t,_,b,e⟩; cases e; exact ⟨_,_,_,g,t,b,rfl⟩
    · rintro ⟨_,_,_,g,t,b,rfl⟩; exact ⟨_,g,_,t,_,b,rfl⟩
  next no =>
    simp only [Bool.and_eq_true,Decl.valid_exact,covers_exact] at no
    exact iff_of_false (by intro h; cases h) (fun h => no ⟨h.1,h.2.1⟩)

def Source.Admits (x : Source n) (u) := ∃ s, x.Typing s ∧ s.Below u

theorem principal (x : Source n) (u) :
    (∃ s, x.infer = some s ∧ s.check u = true) ↔ x.Admits u := by
  simp only [Source.Admits,exact,Summary.check_exact]

end Fresh.Effect.Branch.Nominal
