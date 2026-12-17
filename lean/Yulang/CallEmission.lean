import Yulang.BoundaryShape

/-!
The ordinary application step of Graph::call, between expected and call_result.
The callee arrow and checked argument port are resolved inputs. We interpret
the emitted inclusions, before any later handler or consumer specialization.
Argument omission uses only the incoming rows and emission destinations since
the fresh sink was allocated, together with the pending-method flag.
-/
namespace Yulang.CallEmission
open BoundaryShape (Arrow)

abbrev Link := Nat × Nat
abbrev Site := Nat × Nat × Bool

/-- Both flow and include omit an edge whose endpoints are identical. -/
def link (i j : Nat) : List Link := if i == j then [] else [(i, j)]

def argumentEdges (arg action : Option Nat) (now before : Nat) : List Link :=
  match arg, action with
  | none, _ => []
  | some x, some target => link x target
  | some x, none => [(x, before), (before, now)]

def check (a : Arrow) (checked : Nat) (arg action : Option Nat) (now before after : Nat)
    (flow edges : List Link) (calls : List Site) : Bool :=
  let fresh := arg.isSome && action.isNone
  decide (a.2.2 < before) && decide (now < before) &&
  arg.all (fun i => decide (i < before)) && action.all (fun i => decide (i < before)) &&
  after == (if fresh then before + 1 else before) &&
  flow == link checked a.1 &&
  edges.isPerm (link a.2.2 now ++ argumentEdges arg action now before) &&
  calls == (if fresh then [(before, a.2.2, true)] else [])

def checkArgument (row : Nat) (incoming emissions : List Nat) (pending : Bool)
    (actual : Option Nat) : Bool :=
  actual == (if pending || !incoming.isEmpty || emissions.contains row then some row else none)

variable {a : Arrow} {checked now before after : Nat} {arg action : Option Nat}
    {flow edges : List Link} {calls : List Site}

structure Emitted (a : Arrow) (checked : Nat) (arg action : Option Nat) (now before after : Nat)
    (flow edges : List Link) (calls : List Site) : Prop where
  latent : a.2.2 < before
  current : now < before
  argument : ∀ i, arg = some i → i < before
  target : ∀ i, action = some i → i < before
  count : after = if arg ≠ none ∧ action = none then before + 1 else before
  value : flow = link checked a.1
  rows : edges.Perm (link a.2.2 now ++ argumentEdges arg action now before)
  sites : calls = if arg ≠ none ∧ action = none then [(before, a.2.2, true)] else []

theorem exact_of_check (h : check a checked arg action now before after flow edges calls = true) :
    Emitted a checked arg action now before after flow edges calls := by
  simp only [check, Bool.and_eq_true_iff, Option.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Option.isSome_iff_ne_none, Option.isNone_iff_eq_none, List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨latent, current⟩, argument⟩, target⟩, count⟩, value⟩, rows⟩, sites⟩ := h
  exact ⟨latent, current, argument, target, count, value, rows, sites⟩

universe u
variable {Key : Type u}

def Holds (rel : Nat → Nat → Prop) (links : List Link) : Prop :=
  ∀ e ∈ links, rel e.1 e.2

def Includes (rows : Nat → Key → Prop) (i j : Nat) : Prop :=
  ∀ k, rows i k → rows j k

/-- A value-flow interpretation may use any reflexive subtyping relation.
Row variables denote arbitrary sets of operations. -/
def Solves (sub : Nat → Nat → Prop) (rows : Nat → Key → Prop) (flow edges : List Link) : Prop :=
  Holds sub flow ∧ Holds (Includes rows) edges

/-- In §5.5c the ordinary argument contributes at invocation. A computation
parameter takes the argument at its declared action instead. -/
def Applies (sub : Nat → Nat → Prop) (rows : Nat → Key → Prop) (a : Arrow)
    (checked : Nat) (arg action : Option Nat) (now : Nat) : Prop :=
  sub checked a.1 ∧ Includes rows a.2.2 now ∧
  ∀ x, arg = some x → Includes rows x (action.getD now)

private theorem holds_link {rel : Nat → Nat → Prop} (refl : ∀ i, rel i i) (i j : Nat) :
    Holds rel (link i j) ↔ rel i j := by
  by_cases eq : i = j
  · subst j
    simp [link, Holds, refl]
  · simp [link, eq, Holds]

private theorem holds_append (rel : Nat → Nat → Prop) (xs ys : List Link) :
    Holds rel (xs ++ ys) ↔ Holds rel xs ∧ Holds rel ys := by
  simp [Holds, or_imp, forall_and]

private theorem solve_iff (emitted : Emitted a checked arg action now before after flow edges calls)
    {sub : Nat → Nat → Prop} (refl : ∀ i, sub i i) (rows : Nat → Key → Prop) :
    Solves sub rows flow edges ↔ sub checked a.1 ∧ Includes rows a.2.2 now ∧
      Holds (Includes rows) (argumentEdges arg action now before) := by
  have eq : Holds (Includes rows) edges ↔
      Holds (Includes rows) (link a.2.2 now ++ argumentEdges arg action now before) := by
    simp only [Holds, emitted.rows.mem_iff]
  rw [Solves, emitted.value, holds_link refl, eq, holds_append,
    holds_link (rel := Includes rows) (fun _ _ h => h)]

/-- The old rows solve the application exactly when they can be extended
to solve the generated constraints. In the consumer case a witness assigns
the new row precisely the argument effects. -/
theorem solutions_iff (h : check a checked arg action now before after flow edges calls = true)
    {sub : Nat → Nat → Prop} (refl : ∀ i, sub i i) (rows : Nat → Key → Prop) :
    (∃ extended, (∀ i < before, extended i = rows i) ∧ Solves sub extended flow edges) ↔
      Applies sub rows a checked arg action now := by
  have emit := exact_of_check h
  simp only [solve_iff emit refl]
  constructor
  · rintro ⟨extended, old, val, latent, argument⟩
    unfold Includes at latent
    rw [old _ emit.latent, old _ emit.current] at latent
    refine ⟨val, latent, ?_⟩
    rintro x rfl
    have hx := old x (emit.argument _ rfl)
    cases action with
    | none =>
      have lower := argument (x, before) (by simp [argumentEdges])
      have upper := argument (before, now) (by simp [argumentEdges])
      intro k mem
      rw [← hx] at mem
      exact (old _ emit.current) ▸ upper k (lower k mem)
    | some target =>
      have inc := (holds_link (rel := Includes extended) (fun _ _ h => h) x target).mp argument
      unfold Includes at inc
      rw [hx, old _ (emit.target _ rfl)] at inc
      exact inc
  · rintro ⟨val, latent, argument⟩
    let extended := fun i => if i = before then rows (arg.getD now) else rows i
    have old (i : Nat) (lt : i < before) : extended i = rows i :=
      ite_eq_right (Nat.ne_of_lt lt)
    refine ⟨extended, old, val, ?_, ?_⟩
    · simpa only [Includes, old _ emit.latent, old _ emit.current] using latent
    cases arg with
    | none => simp [argumentEdges, Holds]
    | some x =>
      have inc := argument x rfl
      have hx := old x (emit.argument _ rfl)
      cases action with
      | none =>
        have fresh : extended before = rows x := by simp [extended]
        simp only [argumentEdges, Holds, List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · simp [Includes, hx, fresh]
        · simpa [Includes, fresh, old _ emit.current] using inc
      | some target =>
        apply (holds_link (rel := Includes extended) (fun _ _ h => h) x target).mpr
        simpa only [Includes, hx, old _ (emit.target _ rfl), Option.getD_some] using inc


variable {row : Nat} {incoming emissions : List Nat} {pending : Bool} {actual : Option Nat}

theorem argument_exact (h : checkArgument row incoming emissions pending actual = true) :
    (actual = none ↔ incoming = [] ∧ row ∉ emissions ∧ pending = false) ∧
    (∀ i, actual = some i ↔ i = row ∧ (incoming ≠ [] ∨ row ∈ emissions ∨ pending = true)) := by
  rw [beq_iff_eq.mp h]
  cases pending <;> cases incoming <;> by_cases mem : row ∈ emissions <;> simp [mem, eq_comm]

/-- Omission preserves the application constraint for solutions supported
by incoming edges, pending work or local emissions. Inclusions alone allow
arbitrary extra keys even at an isolated sink. -/
theorem argument_omission (h : checkArgument row incoming emissions pending actual = true)
    {sub : Nat → Nat → Prop} {rows : Nat → Key → Prop}
    (supported : ∀ k, rows row k →
      (∃ i ∈ incoming, rows i k) ∨ row ∈ emissions ∨ pending = true) :
    Applies sub rows a checked actual action now ↔ Applies sub rows a checked (some row) action now := by
  cases actual with
  | some x =>
    obtain ⟨rfl, _⟩ := ((argument_exact h).2 x).mp rfl
    rfl
  | none =>
    obtain ⟨empty, miss, done⟩ := (argument_exact h).1.mp rfl
    have absent (k : Key) : ¬rows row k := by simpa [empty, miss, done] using supported k
    simp [Applies, Includes, absent]

end Yulang.CallEmission
