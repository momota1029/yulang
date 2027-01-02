import Std

/-!
Ordered observations at one completed call. Coordinates are zero based,
and a name is an abstract ID for an argument or capture path. It may
also represent a group of aliases, with lookup failing on disagreement.
The source frame chooses one ID for a slot or retains its exact index.
P stands for literal payloads, tags and any other address-free fields.
A tie represents an ordered pair of reads.
A fixed index only checks addressability. Its identity across calls, alias
compatibility, completeness of the trace and all unobserved compiler state
are outside these lemmas. They justify neither skipping the Rust elaborator
nor executing a relocated program. Nat arithmetic assumes no machine overflow.
-/
namespace Yuami.Relocate

inductive Axis where
  | slot | boundary | pc
  deriving DecidableEq

structure Frame where
  first : Nat
  cells : Nat
  entry : Nat
  instructions : Nat
  name : Nat → Option Nat
  lookup : Nat → Option Nat
  consistent : ∀ i n, name i = some n → lookup n = some i

def Frame.base (f : Frame) : Axis → Nat
  | .slot | .boundary => f.first
  | .pc => f.entry

-- Boundaries and PC targets may name the point immediately after the region.
def Frame.width (f : Frame) : Axis → Nat
  | .slot => f.cells
  | .boundary => f.cells + 1
  | .pc => f.instructions + 1

inductive Ref where
  | offset (delta : Nat)
  | named (key : Nat)
  | fixed (index : Nat)

def save (f : Frame) (k : Axis) (i : Nat) : Option Ref :=
  if i < f.base k then
    if k = .slot then
      some (match f.name i with | some n => .named n | none => .fixed i)
    else none
  else if i < f.base k + f.width k then some (.offset (i - f.base k))
  else none

def external (f : Frame) (i : Nat) : Option Nat :=
  if i < f.first then some i else none

def load (f : Frame) (k : Axis) : Ref → Option Nat
  | .offset d => if d < f.width k then some (f.base k + d) else none
  | .fixed i => if k = .slot then external f i else none
  | .named n => if k = .slot then (f.lookup n).bind (external f) else none

-- Directly move an original coordinate without constructing a saved reference.
def move (f g : Frame) (k : Axis) (i : Nat) : Option Nat :=
  if i < f.base k then
    if k = .slot then
      match f.name i with
      | some n => (g.lookup n).bind (external g)
      | none => external g i
    else none
  else if i < f.base k + min (f.width k) (g.width k) then
    some (g.base k + (i - f.base k))
  else none

theorem coordinate (f g : Frame) (k : Axis) (i : Nat) :
    (save f k i).bind (load g k) = move f g k i := by
  unfold save move
  split
  · split
    · cases f.name i <;> simp_all [load]
    · rfl
  · split
    · simp only [Option.bind_some, load]
      split <;> split <;> first | rfl | omega
    · split <;> first | rfl | omega

theorem original (f : Frame) (k : Axis) (i : Nat) :
    move f f k i = (save f k i).map (fun _ => i) := by
  unfold save move
  simp only [Nat.min_self]
  split
  · split
    · subst k
      cases h : f.name i with
      | none => simp_all [external, Frame.base]
      | some n => simp_all [external, Frame.base, f.consistent i n h]
    · rfl
  · split
    · simp only [Option.map_some, Option.some.injEq]
      omega
    · rfl

inductive Token (P A : Type) where
  | literal (payload : P)
  | read (slot : A)
  | write (slot : A)
  | bound (index : A)
  | jump (target : A)
  | tie (left right : A)
  deriving DecidableEq

variable {P A B : Type}

def lift (tr : Axis → A → Option B) : Token P A → Option (Token P B)
  | .literal p => some (.literal p)
  | .read i => (tr .slot i).map Token.read
  | .write i => (tr .slot i).map Token.write
  | .bound i => (tr .boundary i).map Token.bound
  | .jump i => (tr .pc i).map Token.jump
  | .tie i j => do return .tie (← tr .slot i) (← tr .slot j)

def trace (tr : Axis → A → Option B) : List (Token P A) → Option (List (Token P B))
  | [] => some []
  | x :: xs => do return (← lift tr x) :: (← trace tr xs)

theorem token_move (f g : Frame) (x : Token P Nat) :
    (lift (save f) x).bind (lift (load g)) = lift (move f g) x := by
  cases x <;> simp only [lift, ← coordinate]
  case literal => rfl
  case read i => cases save f .slot i <;> rfl
  case write i => cases save f .slot i <;> rfl
  case bound i => cases save f .boundary i <;> rfl
  case jump i => cases save f .pc i <;> rfl
  case tie i j =>
    cases save f .slot i <;> cases save f .slot j <;> simp [lift]

theorem relocate (f g : Frame) (xs : List (Token P Nat)) :
    (trace (save f) xs).bind (trace (load g)) = trace (move f g) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trace, ← token_move, ← ih]
    cases lift (save f) x <;> cases trace (save f) xs <;> simp [trace]

theorem token_original (f : Frame) (x : Token P Nat) :
    lift (move f f) x = (lift (save f) x).map (fun _ => x) := by
  cases x <;> simp only [lift, original]
  case literal => rfl
  case read i => cases save f .slot i <;> rfl
  case write i => cases save f .slot i <;> rfl
  case bound i => cases save f .boundary i <;> rfl
  case jump i => cases save f .pc i <;> rfl
  case tie i j => cases save f .slot i <;> cases save f .slot j <;> rfl

theorem roundtrip (f : Frame) (xs : List (Token P Nat)) (saved : List (Token P Ref))
    (ok : trace (save f) xs = some saved) : trace (load f) saved = some xs := by
  suffices trace (move f f) xs = (trace (save f) xs).map (fun _ => xs) by
    rw [← relocate, ok] at this
    exact this
  clear ok saved
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trace, ih, token_original]
    cases lift (save f) x <;> cases trace (save f) xs <;> rfl

-- Check the two sequences in lockstep, stopping at the first mismatch.
def agrees [DecidableEq P] (g : Frame) :
    List (Token P Ref) → List (Token P Nat) → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (lift (load g) x = some y) && agrees g xs ys
  | _, _ => false

theorem lockstep [DecidableEq P] (g : Frame)
    (saved : List (Token P Ref)) (observed : List (Token P Nat)) :
    agrees g saved observed = true ↔ trace (load g) saved = some observed := by
  induction saved generalizing observed with
  | nil => cases observed <;> simp [agrees, trace]
  | cons x xs ih =>
    cases observed <;> simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, ih, trace]
    all_goals
      cases lift (load g) x <;> cases trace (load g) xs <;> simp

-- Guard the whole interval too. Equal tokens alone need not mention the
-- highest slot or the last PC, and therefore need not fix either length.
def check [DecidableEq P] (f g : Frame) (xs observed : List (Token P Nat)) : Bool :=
  decide (f.cells = g.cells ∧ f.instructions = g.instructions) &&
    match trace (save f) xs with
    | none => false
    | some saved => agrees g saved observed

theorem comparison [DecidableEq P] (f g : Frame) (xs observed : List (Token P Nat)) :
    check f g xs observed = true ↔
      f.cells = g.cells ∧ f.instructions = g.instructions ∧
        trace (move f g) xs = some observed := by
  unfold check
  rw [← relocate]
  cases trace (save f) xs <;> simp [lockstep, and_assoc]

section Examples

private def frame (first entry port : Nat) : Frame where
  first := first
  entry := entry
  cells := 2
  instructions := 3
  name := fun i => if i = port then some 0 else none
  lookup := fun _ => some port
  consistent := by
    intro i n h
    split at h
    · subst i
      rfl
    · contradiction

private def old := frame 5 10 2
private def now := frame 8 20 4
private def missing : Frame := { now with
  name := fun _ => none
  lookup := fun _ => none
  consistent := by simp
}

-- Slot 2 follows the name, 1 is fixed and 5,6 are local. Both end
-- coordinates are legal, including the one just past the final step.
private def sample : List (Token Nat Nat) :=
  [.literal 8, .read 2, .write 5, .tie 1 6, .bound 7, .jump 13]

example : check old now sample
    [.literal 8, .read 4, .write 8, .tie 1 9, .bound 10, .jump 23] = true := by decide +kernel
example : (trace (save old) sample).bind (trace (load missing)) = none := by decide +kernel
example : save old .slot 7 = none := by decide +kernel
example : save old .pc 9 = none := by decide +kernel
example : save old .boundary 4 = none := by decide +kernel
example : load old .slot (.fixed 5) = none := by decide +kernel

example : check old { now with cells := 3 } ([] : List (Token Nat Nat)) [] = false := by
  decide +kernel

end Examples

#print axioms relocate
#print axioms roundtrip
#print axioms comparison

end Yuami.Relocate
