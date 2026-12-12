import Fresh.Solver

namespace Fresh.Qualified

/-- One free parameter. A local value binds the sole variable in its body. -/
inductive Receiver where
  | var
  | record (key : String) (value : Receiver)
  | bind (value body : Receiver)

def Receiver.eval (x : Input) : Receiver → Input
  | .var => x
  | .record k v => .field k (v.eval x)
  | .bind v b => b.eval (v.eval x)

inductive Shape where
  | param
  | record (key : String) (value : Shape)

def lower (s : Shape) : Receiver → Shape
  | .var => s
  | .record k v => .record k (lower s v)
  | .bind v b => lower (lower s v) b

def Shape.fill (x : Input) : Shape → Input
  | .param => x
  | .record k v => .field k (v.fill x)

theorem lower_exact (r : Receiver) (s : Shape) (x : Input) :
    (lower s r).fill x = r.eval (s.fill x) := by
  induction r generalizing s <;> simp_all [lower, Shape.fill, Receiver.eval]

def Shape.raw : Shape → Raw
  | .param => .var 0
  | .record k v => .record k v.raw

private theorem generate_shape (v : Shape) (x : Input) :
    let o := generate [.param 0] 1 v.raw
    v.raw.slots = 0 ∧ o.constraints = [] ∧
      o.body.eval (assign [x]) = (v.fill x).ty := by
  induction v <;> simp_all [Shape.raw, Raw.slots, generate, Symbolic.eval,
    Shape.fill, Input.ty, assign]

/-- Distinct identity, independent of duplicate imports. -/
def unique (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | i :: rest => if rest.all (· == i) then some i else none

def Only (xs : List Nat) (i : Nat) := i ∈ xs ∧ ∀ j ∈ xs, j = i

theorem unique_exact (xs : List Nat) (i : Nat) : unique xs = some i ↔ Only xs i := by
  cases xs with
  | nil => simp [unique, Only]
  | cons a l =>
    constructor
    · simp only [unique]
      split
      · rename_i h
        intro e
        cases e
        exact ⟨by simp, fun j hj => (List.mem_cons.mp hj).elim id
          (fun hj' => eq_of_beq (List.all_eq_true.mp h j hj'))⟩
      · intro h; contradiction
    · rintro ⟨_, h⟩
      have e := h a (by simp)
      subst i
      have all : l.all (· == a) = true :=
        List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr (h j (by simp [hj]))
      simp [unique, all]

/-- Candidate identities are independent of the result language. -/
structure Signatures (α : Type) where
  roles : String → List Nat
  result : Nat → String → α

abbrev Scope := Signatures Base

inductive Binding where
  | field (scheme : Scheme)
  | role (id : Nat) (result : Base)

/-- Known records with a different label lie outside this fragment. -/
def generalize (d : Scope) (r : Receiver) (k : String) : Option Binding :=
  match lower .param r with
  | .record j v =>
    if j = k then some (.field (synth [] (.lam v.raw))) else none
  | .param =>
    match d.roles k with
    | [] => some (.field (synth [] (.lam (.get (.var 0) k))))
    | i :: is => (unique (i :: is)).map fun a => .role a (d.result a k)

structure Call where
  arg : Input
  visible : Nat → Input → List Nat

structure Answer where
  ty : Ty
  evidence : Option Nat

def useAt (c : Call) : Binding → Option Answer
  | .field s =>
    match s.instantiate [c.arg] with
    | some (.arr _ t) => some ⟨t, none⟩
    | _ => none
  | .role i b =>
    (unique (c.visible i c.arg)).map fun e => ⟨.atom b, some e⟩

private theorem known (v : Shape) (c : Call) :
    useAt c (.field (synth [] (.lam v.raw))) = some ⟨(v.fill c.arg).ty, none⟩ := by
  obtain ⟨hs, hc, ht⟩ := generate_shape v c.arg
  simp [useAt, Scheme.instantiate, synth, Raw.slots, hs, generate, Output.run,
    hc, Symbolic.eval, ht]

private theorem fallback (k : String) (c : Call) (a : Answer) :
    useAt c (.field (synth [] (.lam (.get (.var 0) k)))) = some a ↔
      ∃ v, c.arg = .field k v ∧ a = ⟨v.ty, none⟩ := by
  cases h : c.arg <;>
    simp [useAt, Scheme.instantiate, synth, Raw.slots, generate, Output.run,
      Symbolic.eval, Constraint.check, assign, h, Input.ty, accepts, project, any_ok]
  rename_i l v
  by_cases e : l = k <;> simp [e, eq_comm, Ne.symm]

/-- The definition is classified by its behavior under *all* substitutions. -/
def Picks (d : Scope) (r : Receiver) (k : String) : Option Nat → Prop
  | none => (∀ x, ∃ v, r.eval x = .field k v) ∨
      ((∀ x, r.eval x = x) ∧ d.roles k = [])
  | some i => (∀ x, r.eval x = x) ∧ Only (d.roles k) i

def choice : Binding → Option Nat
  | .field _ => none
  | .role i _ => some i

private theorem param_iff (r : Receiver) :
    (∀ x, r.eval x = x) ↔ lower .param r = .param := by
  have h (x) : r.eval x = (lower .param r).fill x := (lower_exact r .param x).symm
  simp only [h]
  cases lower .param r with
  | param => simp [Shape.fill]
  | record j v =>
    exact iff_of_false (fun p => by have := p .any; contradiction) (by simp)

private theorem record_iff (r : Receiver) (k : String) :
    (∀ x, ∃ v, r.eval x = .field k v) ↔ ∃ v, lower .param r = .record k v := by
  have h (x) : r.eval x = (lower .param r).fill x := (lower_exact r .param x).symm
  simp only [h]
  cases lower .param r with
  | param =>
    exact iff_of_false (fun p => by obtain ⟨v, e⟩ := p .any; contradiction) (by simp)
  | record j v => simp [Shape.fill]; exact ⟨fun p => p .any, fun e _ => e⟩

theorem selection_exact (d r k i) :
    (∃ b, generalize d r k = some b ∧ choice b = i) ↔ Picks d r k i := by
  cases i <;> simp only [Picks, param_iff, record_iff, generalize, ← unique_exact]
  all_goals
    cases lower .param r with
    | record j v => by_cases h : j = k <;> simp [h, choice]
    | param =>
      cases d.roles k with
      | nil => simp [choice, unique]
      | cons a l => simp only [reduceCtorEq, Option.map_eq_some_iff]; cases e : unique (a :: l) <;> simp [choice]

def Serves (d : Scope) (r : Receiver) (k : String) (c : Call) (a : Answer) :
    Option Nat → Prop
  | none => ∃ v, r.eval c.arg = .field k v ∧ a = ⟨v.ty, none⟩
  | some i => ∃ e, Only (c.visible i (r.eval c.arg)) e ∧
      a = ⟨.atom (d.result i k), some e⟩

theorem instance_exact {d r k b} (ok : generalize d r k = some b) (c a) :
    useAt c b = some a ↔ Serves d r k c a (choice b) := by
  have h : r.eval c.arg = (lower .param r).fill c.arg := (lower_exact r .param _).symm
  unfold generalize at ok
  cases eq : lower .param r with
  | record j v =>
    rw [eq] at ok h
    by_cases e : j = k
    · subst j
      simp at ok
      subst b
      simp [known, choice, Serves, h, Shape.fill, eq_comm]
    · simp [e] at ok
  | param =>
    rw [eq] at ok h
    cases er : d.roles k with
    | nil =>
      simp [er] at ok
      subst b
      simpa [choice, Serves, h, Shape.fill] using fallback k c a
    | cons i l =>
      simp [er] at ok
      obtain ⟨j, _, rfl⟩ := ok
      simp [useAt, choice, Serves, h, Shape.fill, unique_exact]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm

def inferLet (d : Scope) (r : Receiver) (k : String) (cs : List Call) :
    Option (List Answer) := do
  let b ← generalize d r k
  cs.mapM fun c => useAt c b

inductive Uses (d : Scope) (r : Receiver) (k : String) (i : Option Nat) :
    List Call → List Answer → Prop where
  | nil : Uses d r k i [] []
  | cons : Serves d r k c a i → Uses d r k i cs as → Uses d r k i (c :: cs) (a :: as)

private theorem uses_exact {d r k b} (ok : generalize d r k = some b) (cs : List Call) (as) :
    cs.mapM (fun c => useAt c b) = some as ↔ Uses d r k (choice b) cs as := by
  induction cs generalizing as with
  | nil =>
    constructor
    · intro h; change some [] = some as at h; cases h; constructor
    · intro h; cases h; rfl
  | cons c cs ih =>
    constructor
    · simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq]
      rintro ⟨a, ha, tail, ht, rfl⟩
      exact .cons ((instance_exact ok c a).mp ha) ((ih _).mp ht)
    · intro h
      cases h with
      | cons ha ht =>
        rw [List.mapM_cons, (instance_exact ok _ _).mpr ha, (ih _).mpr ht]
        rfl

theorem let_exact (d r k cs as) :
    inferLet d r k cs = some as ↔ ∃ i, Picks d r k i ∧ Uses d r k i cs as := by
  simp only [inferLet, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, ok, h⟩
    exact ⟨_, (selection_exact _ _ _ _).mp ⟨b, ok, rfl⟩, (uses_exact ok _ _).mp h⟩
  · rintro ⟨i, hp, hu⟩
    obtain ⟨b, ok, rfl⟩ := (selection_exact _ _ _ _).mpr hp
    exact ⟨b, ok, (uses_exact ok _ _).mpr hu⟩

end Fresh.Qualified
