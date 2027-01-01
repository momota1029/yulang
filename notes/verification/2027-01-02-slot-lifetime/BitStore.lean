/-! A register seen by the observer, the snapshot and the next guard.
The snapshot can fail and may inspect the complete old state. -/
namespace BitStore

inductive Cell (V : Type) where
  | plain (b : Bool)
  | tagged (v : V) (b : Bool)
  | other (v : V)

variable {V S : Type}

def update (old : Cell V) (bit : Bool) : Cell V :=
  match old with
  | .plain _ => .plain bit
  | .tagged _ _ | .other _ => Cell.plain bit

structure State (V S : Type) where
  cells : Nat → Cell V
  log : S

def put (s : State V S) (i : Nat) (x : Cell V) (log : S) : State V S :=
  ⟨fun j => if j = i then x else s.cells j, log⟩

-- A jump triggers the ordinary handler and choice machinery. No jump
-- means the unchanged suffix starts at the returned PC.
structure Next where
  pc : Nat
  jump : Option Nat

def branch (pc target : Nat) (b : Bool) : Next :=
  ⟨pc + 1, if b then none else some target⟩

def guard (cells : Nat → Cell V) (pc : Nat) (following : Option (Nat × Nat)) : Option Next :=
  match following with
  | none => some ⟨pc, none⟩
  | some (test, target) =>
    match cells test with
    | .plain bit | .tagged _ bit => some (branch pc target bit)
    | .other _ => none

def forward (cells : Nat → Cell V) (pc i : Nat) (b : Bool)
    (following : Option (Nat × Nat)) : Option Next :=
  match following with
  | some (test, target) =>
    if test = i then some (branch pc target b)
    else guard cells pc following
  | none => guard cells pc following

-- Compare after the next conditional (if present). An unrelated guard
-- is executed by the normal reader, modelled by the fallback in forward.
theorem store_next (s : State V S) (i pc : Nat) (b : Bool)
    (following : Option (Nat × Nat))
    (notify : Nat → Bool → S → Option S)
    (snapshot : Nat → (Nat → Cell V) → S → Option S) :
    (do
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (update (s.cells i) b) log
      return (t, forward t.cells pc i b following))
    =
    (do
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (.plain b) log
      return (t, guard t.cells pc following)) := by
  have same : update (s.cells i) b = Cell.plain b := by cases s.cells i <;> rfl
  rw [same]
  cases following with
  | none => rfl
  | some pair =>
    obtain ⟨test, target⟩ := pair
    by_cases h : test = i
    · simp [forward, h, guard, put]
    · simp [forward, h]

#print axioms store_next
end BitStore
