import Fresh.ScriptSuffix

/-! §3.6, §3c, §5.3. Count one class of requests (an operation,
    or a set of possible interception sites) up to two. Row variables
    and concrete emissions are seeds. At a join, arms are alternatives;
    ordinary predecessors may all execute. Feedback is allowed. -/
namespace Fresh.ScriptSuffix.Multiplicity

structure Gate where
  row : Nat
  seed : Nat
  choice : Bool
  repeated : Bool
  inputs : List Nat
  deriving Repr

abbrev Graph := List Gate
abbrev Counts := Nat → Nat

def merge (choice : Bool) (x y : Nat) := if choice then max x y else x + y

def total (choice : Bool) (c : Counts) : List Nat → Nat
  | [] => 0
  | i :: is => merge choice (c i) (total choice c is)

def Gate.count (g : Gate) (c : Counts) (copies : Nat) :=
  let n := g.seed + total g.choice c g.inputs
  if g.repeated then copies * n else n

/-- Finite evidence for at least n requests, in the row abstraction.
    Unfolding can stop at zero, even inside a recursive component.
    A loop can evaluate its body any finite number of times. -/
inductive Possible (p : Graph) : Nat → Nat → Prop
  | zero (i) : Possible p i 0
  | fire (g : Gate) (mem : g ∈ p) (c : Counts) (copies n : Nat)
      (children : ∀ i ∈ g.inputs, Possible p i (c i))
      (le : n ≤ g.count c copies) : Possible p g.row n

def Closed (p : Graph) (c : Counts) := ∀ g ∈ p, min 2 (g.count c 2) ≤ c g.row

private theorem merged (choice : Bool) (c d : Counts) (xs : List Nat)
    (le : ∀ i ∈ xs, min 2 (c i) ≤ d i) :
    min 2 (total choice c xs) ≤ total choice d xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have l := le x (by simp)
    have r := ih fun i m => le i (List.mem_cons_of_mem x m)
    simp only [total,merge]
    split <;> omega

theorem sound (p : Graph) (d : Counts) (ok : Closed p d)
    {i n : Nat} (h : Possible p i n) : min 2 n ≤ d i := by
  induction h with
  | zero => simp
  | fire g m c k n _ le ih =>
    have a := merged g.choice c d g.inputs ih
    have b := ok g m
    simp only [Gate.count] at le b
    split at le <;> rename_i rep <;> simp only [rep, Bool.false_eq_true, ↓reduceIte] at b
    · by_cases empty : g.seed + total g.choice c g.inputs = 0
      · rw [empty, Nat.mul_zero] at le
        omega
      · omega
    · omega

/-- A worklist reports each strict increase. The order is immaterial
    provided that the input counts at that point justify the increase. -/
def set (c : Counts) (i n : Nat) : Counts := fun j => if i = j then n else c j

def replay (p : Graph) (c : Counts) : List (Nat × Nat) → Counts
  | [] => c
  | (i,n)::steps =>
    let ok := p.any fun g => decide (g.row = i ∧ n ≤ min 2 (g.count c 2))
    replay p (if ok then set c i n else c) steps

def solved (p : Graph) (steps : List (Nat × Nat)) := replay p (fun _ => 0) steps

def check (p : Graph) (steps : List (Nat × Nat)) :=
  let c := solved p steps
  p.all fun g => decide (min 2 (g.count c 2) ≤ c g.row)

theorem justified (p : Graph) (steps : List (Nat × Nat)) (i : Nat) :
    Possible p i (solved p steps i) ∧ solved p steps i ≤ 2 := by
  have aux (c : Counts) (trace : List (Nat × Nat))
      (h : ∀ j, Possible p j (c j) ∧ c j ≤ 2) :
      Possible p i (replay p c trace i) ∧ replay p c trace i ≤ 2 := by
    induction trace generalizing c with
    | nil => exact h _
    | cons head rest ih =>
      obtain ⟨j,n⟩ := head
      rw [replay]
      apply ih
      split
      · rename_i ok
        obtain ⟨g,mem,b⟩ := List.any_eq_true.mp ok
        obtain ⟨eq,le⟩ := of_decide_eq_true b
        intro k
        simp only [set]
        split
        · subst k
          subst j
          exact ⟨.fire g mem c 2 n (fun x _ => (h x).1) (by omega),by omega⟩
        · exact h k
      · exact h
  exact aux (fun _ => 0) steps fun j => ⟨.zero j, by decide⟩

theorem exact (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i k : Nat) (small : k ≤ 2) :
    k ≤ solved p steps i ↔ Possible p i k := by
  constructor
  · intro le
    have down {j n : Nat} (h : Possible p j n) (b : k ≤ n) : Possible p j k := by
      cases h with
      | zero => have : k = 0 := by omega
                subst k
                exact .zero _
      | fire g m c r n child cap => exact .fire g m c r k child (by omega)
    exact down (justified p steps i).1 le
  · intro h
    have closed : Closed p (solved p steps) := by
      intro g m
      exact of_decide_eq_true (List.all_eq_true.mp ok g m)
    have le := sound p _ closed h
    omega

/-- The inner arm supplies the first reply. Every further request
    reaches the enclosing handler when the inner arm resumes bare. -/
def Accepts (first later : Prop) (n : Nat) :=
  (1 ≤ n → first) ∧ (2 ≤ n → later)

theorem shallow (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i : Nat) (first later : Prop) :
    Accepts first later (solved p steps i) ↔
      ∀ n, Possible p i n → Accepts first later n := by
  constructor
  · intro h n m
    have le : min 2 n ≤ solved p steps i := by
      apply sound p _ _ m
      intro g mg
      exact of_decide_eq_true (List.all_eq_true.mp ok g mg)
    exact ⟨fun _ => h.1 (by omega), fun _ => h.2 (by omega)⟩
  · intro h
    exact h _ (justified p steps i).1

def replies {α : Type} (inner outer : α) : Nat → List α
  | 0 => []
  | n+1 => inner :: List.replicate n outer

theorem returned {α : Type} (a b : α) (read : α → Prop) (n : Nat) :
    (∀ x ∈ replies a b n, read x) ↔ Accepts (read a) (read b) n := by
  cases n with
  | zero => simp [replies,Accepts]
  | succ n =>
    cases n with
    | zero => simp [replies,Accepts]
    | succ n => simp [replies,Accepts,List.mem_replicate]

theorem execute (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i : Nat) {α : Type} (a b : α) (read : α → Prop) :
    Accepts (read a) (read b) (solved p steps i) ↔
      ∀ n, Possible p i n → ∀ x ∈ replies a b n, read x := by
  simp only [shallow p steps ok,returned]

end Fresh.ScriptSuffix.Multiplicity
