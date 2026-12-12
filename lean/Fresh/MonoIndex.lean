import Std

/-! Persistent natural-number index. Address 0 denotes the root.
    At a positive address, inspect the low bit of its predecessor and
    descend with the remaining bits. Unmodified subtrees are shared. -/
namespace Fresh.Mono

inductive Index (α : Type) where
  | empty
  | node (value : Option α) (left right : Index α)

namespace Index
variable {α : Type}

def height (i : Nat) := Nat.log2 (i + 1) + 1

@[simp] theorem height_zero : height 0 = 1 := rfl

theorem height_succ (i : Nat) : height (i+1) = height (i/2) + 1 := by
  unfold height
  apply congrArg Nat.succ
  rw [Nat.log2_eq_iff (by omega)]
  have lo := Nat.log2_self_le (n := i/2+1) (by omega)
  have hi := Nat.lt_log2_self (n := i/2+1)
  constructor <;> rw [Nat.pow_succ] <;> omega

def value : Index α → Option α
  | .empty => none
  | .node v _ _ => v

def left : Index α → Index α
  | .empty => .empty
  | .node _ l _ => l

def right : Index α → Index α
  | .empty => .empty
  | .node _ _ r => r

def read : Index α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, i+1 =>
      if i % 2 = 0 then l.read (i/2) else r.read (i/2)

def write (t : Index α) (i : Nat) (x : α) : Index α :=
  match i with
  | 0 => .node (some x) t.left t.right
  | j+1 =>
    if j % 2 = 0 then .node t.value (t.left.write (j/2) x) t.right
    else .node t.value t.left (t.right.write (j/2) x)
termination_by i
decreasing_by all_goals exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

@[simp] theorem read_empty (i : Nat) : (empty : Index α).read i = none := rfl

theorem read_zero (t : Index α) : t.read 0 = t.value := by cases t <;> rfl

theorem read_succ (t : Index α) (i : Nat) :
    t.read (i+1) = if i % 2 = 0 then t.left.read (i/2) else t.right.read (i/2) := by
  cases t with
  | empty => split <;> rfl
  | node => rfl

@[simp] theorem read_write (t : Index α) (i : Nat) (x : α) (j : Nat) :
    (t.write i x).read j = if j = i then some x else t.read j := by
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    cases i with
    | zero =>
      rw [write]
      cases j with
      | zero => rfl
      | succ j => rw [read_succ,read_succ]; rfl
    | succ i =>
      have recStep := ih (i/2) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      rw [write]
      cases j with
      | zero => rw [read_zero,read_zero]; split <;> rfl
      | succ j =>
        rw [read_succ,read_succ]
        by_cases l : i % 2 = 0 <;> by_cases r : j % 2 = 0 <;>
          simp only [l,r,↓reduceIte,left,right,recStep,Nat.succ.injEq] <;>
          first
          | rw [ite_eq_right (show j ≠ i by omega)]
          | simp only [show j / 2 = i / 2 ↔ j = i by constructor <;> intro <;> omega]

/-- Charge one probe for each root examined, including an empty
    subtree. Missing paths stop early. -/
def readMetered : Index α → Nat → Option α × Nat
  | .empty, _ => (none,1)
  | .node v _ _, 0 => (v,1)
  | .node _ l r, i+1 =>
    let p := if i % 2 = 0 then l.readMetered (i/2) else r.readMetered (i/2)
    (p.1,p.2 + 1)

def readCost (t : Index α) (i : Nat) := (t.readMetered i).2

theorem readMetered_fst (t : Index α) (i : Nat) : (t.readMetered i).1 = t.read i := by
  induction t generalizing i with
  | empty => rfl
  | node v l r hl hr =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [readMetered,read]
      split
      · exact hl _
      · exact hr _

theorem readCost_le (t : Index α) (i : Nat) : t.readCost i ≤ height i := by
  induction t generalizing i with
  | empty => exact Nat.succ_le_succ (Nat.zero_le _)
  | node v l r hl hr =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ i =>
      rw [readCost,readMetered,height_succ]
      split
      · exact Nat.succ_le_succ (hl _)
      · exact Nat.succ_le_succ (hr _)

/-- One unit per constructed node. The sibling is reused unchanged.
    Counts exclude arithmetic on addresses and the size of the payload. -/
def writeMetered (t : Index α) (i : Nat) (x : α) : Index α × Nat :=
  match i with
  | 0 => (.node (some x) t.left t.right,1)
  | j+1 =>
    if j % 2 = 0 then
      let p := t.left.writeMetered (j/2) x
      (.node t.value p.1 t.right,p.2 + 1)
    else
      let p := t.right.writeMetered (j/2) x
      (.node t.value t.left p.1,p.2 + 1)
termination_by i
decreasing_by all_goals exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

def writeCost (t : Index α) (i : Nat) (x : α) := (t.writeMetered i x).2

theorem writeMetered_eq (t : Index α) (i : Nat) (x : α) :
    t.writeMetered i x = (t.write i x,height i) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    cases i with
    | zero => rw [writeMetered,write,height_zero]
    | succ i =>
      have step := ih (i/2) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      rw [writeMetered,write,height_succ]
      simp only [step]
      split <;> rfl

theorem writeMetered_fst (t : Index α) (i : Nat) (x : α) :
    (t.writeMetered i x).1 = t.write i x := by rw [writeMetered_eq]

theorem writeCost_eq (t : Index α) (i : Nat) (x : α) :
    t.writeCost i x = height i := by rw [writeCost,writeMetered_eq]

theorem writeCost_le (t : Index α) (i : Nat) (x : α) :
    t.writeCost i x ≤ height i := Nat.le_of_eq (writeCost_eq t i x)

/-- Size counts the live tree, excluding empty markers. -/
def nodes : Index α → Nat
  | .empty => 0
  | .node _ l r => l.nodes + r.nodes + 1

theorem nodes_write_le (t : Index α) (i : Nat) (x : α) :
    (t.write i x).nodes ≤ t.nodes + height i := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    have parts : t.left.nodes + t.right.nodes ≤ t.nodes := by
      cases t with
      | empty => exact Nat.le_refl _
      | node => exact Nat.le_succ _
    cases i with
    | zero =>
      rw [write,nodes,height_zero]
      exact Nat.succ_le_succ parts
    | succ i =>
      have step := ih (i/2) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      rw [write,height_succ]
      split
      · have h := step t.left
        rw [nodes]
        omega
      · have h := step t.right
        rw [nodes]
        omega

end Index
end Fresh.Mono
