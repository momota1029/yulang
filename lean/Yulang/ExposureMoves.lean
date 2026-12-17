import Yulang.ExposureReplay

/-!
# Local propagation instructions used by the Rust traversal

The plan determines which edge families a visit scans and which mode
the child receives. Read the layout lazily from the original arrays.
There is no product closure, transposed graph or flattened table to
construct in Rust.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Native

inductive Mode where
  | pos | neg | pred
  deriving Repr, DecidableEq

def mode (b : Bool) := if b then Mode.pos else Mode.neg

def site (m : Mode) (i : Nat) : Site :=
  match m with
  | .pos => .inspect (i,true)
  | .neg => .inspect (i,false)
  | .pred => .follow i

def column : Mode → Nat
  | .pos => 0 | .neg => 1 | .pred => 2

theorem role_site (b : Bool) (i : Nat) :
    site (mode b) i = .inspect (i,b) := by cases b <;> rfl

theorem offset (m : Mode) (i : Nat) : key (site m i) = 3*i + column m := by
  cases m <;> rfl

theorem address {m n : Mode} {i j : Nat} :
    key (site m i) = key (site n j) ↔ i = j ∧ m = n := by
  cases m <;> cases n <;> simp [offset,column] <;> omega

inductive Form where
  | atom | arrow | child | product | earlier

def kind : Shape → Form
  | .atom => .atom
  | .arrow .. => .arrow
  | .child .. => .child
  | .product .. => .product

inductive Family where
  | fromRoot | predecessors | alternatives
  | input | output | child | fields | named

abbrev Action := Family × Mode

def plan (b : Bool) : Form → List Action
  | .atom => if b then [(.fromRoot,.pred)] else []
  | .arrow => [(.input,mode (!b)), (.output,mode b)]
  | .child => [(.child,mode b)]
  | .product => [(if b then .fields else .named,mode b)]
  | .earlier => [(.predecessors,.pred),(.alternatives,.pos)]

def family (g : Layout) (i : Nat) : Family → List Nat
  | .fromRoot => [root g i]
  | .predecessors => (read g i).before
  | .alternatives => (read g i).bounds
  | f =>
    match f,(read g i).shape with
    | .input,.arrow j .. => [j]
    | .output,.arrow _ j _ => [j]
    | .child,.child j => [j]
    | .fields,.product js _ => js
    | .named,.product _ js => js
    | _,_ => []

def send (g : Layout) (i : Nat) (a : Action) : List Site :=
  (family g i a.1).map (site a.2)

def move (g : Layout) (i : Nat) (m : Mode) :=
  let branch := if m = .pred then Form.earlier else kind (read g i).shape
  (plan (m = .pos) branch).flatMap (send g i)

theorem move_eq (g : Layout) (i : Nat) (m : Mode) :
    move g i m = work g (site m i) := by
  cases m <;> cases v : (read g i).shape <;>
    simp [move,plan,kind,site,v,send,family,work,direct,mode,List.map_map,
      Function.comp_def] <;> rfl

theorem adjacent (g : Layout) (i : Nat) (lt : i < g.size) (m : Mode) :
    next (expanded g) (key (site m i)) = (move g i m).map key := by
  have valid := (key_lt (site m i) g.size).mpr (by cases m <;> exact lt)
  simp [next,expanded,valid,move_eq]

/-- The Rust stack stores two indices and is pushed from left to right.
This is precisely the order of the abstract top-first list. -/
theorem push (g : Layout) (i : Nat) (lt : i < g.size) (m : Mode)
    (xs : List (Nat × Pair)) (w : Pair) :
    (xs.reverse ++ (move g i m).map fun s => (key s,w)).reverse =
      Packed.emit (expanded g) (key (site m i)) w ++ xs := by
  simp [Packed.emit,adjacent g i lt m,List.map_map,Function.comp_def]

theorem selected :
    ∀ (a b : Pair) (s : WeakDisplays.Role), (a ||| b) &&& bit s != 0 ↔
      a.getLsbD (slot s) ∨ b.getLsbD (slot s) := by
  intro a b s; cases s <;> revert a b <;> decide +kernel

end Yulang.UnifiedInference.SccProjection.Exposure.Native
