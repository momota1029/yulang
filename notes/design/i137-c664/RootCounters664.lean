import Std

namespace Dots.I137.C664.Counters

/-- Abstract completed root-prefix elements. The second parameter is the
number of emitted structural records during this element's processing.
It is not inferred from text width in this local model. -/
inductive Element where
  | token (bytes records : Nat)
  | node (bytes records : Nat)
  deriving DecidableEq, Repr

structure Cursor where
  childIndex : Nat
  nodeOrdinal : Nat
  recordOrdinal : Nat
  byteStart : Nat
  deriving DecidableEq, Repr

def Cursor.advance (cursor : Cursor) : Element → Cursor
  | .token width records =>
    ⟨cursor.childIndex + 1, cursor.nodeOrdinal, cursor.recordOrdinal + records,
      cursor.byteStart + width⟩
  | .node width records =>
    ⟨cursor.childIndex + 1, cursor.nodeOrdinal + 1, cursor.recordOrdinal + records,
      cursor.byteStart + width⟩

def traverse (cursor : Cursor) (xs : List Element) : Cursor :=
  xs.foldl Cursor.advance cursor

def Element.width : Element → Nat
  | .token w _ | .node w _ => w

def Element.records : Element → Nat
  | .token _ r | .node _ r => r

def Element.nodes : Element → Nat
  | .token _ _ => 0
  | .node _ _ => 1

theorem counters_exact (cursor : Cursor) (xs : List Element) :
    traverse cursor xs = ⟨cursor.childIndex + xs.length,
      cursor.nodeOrdinal + (xs.map Element.nodes).sum,
      cursor.recordOrdinal + (xs.map Element.records).sum,
      cursor.byteStart + (xs.map Element.width).sum⟩ := by
  induction xs generalizing cursor with
  | nil => simp [traverse]
  | cons x xs ih =>
    change traverse (cursor.advance x) xs = _
    rw [ih]
    cases x <;> simp [Cursor.advance, Element.nodes, Element.records, Element.width, Nat.add_assoc] <;> omega

/-- A clean token shifts the raw child index and byte position of a later
root node, but it does not renumber root nodes or structural records. -/
theorem insert_clean_token (c : Cursor) (left right : List Element) (w : Nat) :
    let a := traverse c (left ++ right)
    let b := traverse c (left ++ .token w 0 :: right)
    b.childIndex = a.childIndex + 1 ∧ b.byteStart = a.byteStart + w ∧
    b.nodeOrdinal = a.nodeOrdinal ∧ b.recordOrdinal = a.recordOrdinal := by
  simp only [counters_exact, List.length_append, List.length_cons,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    Element.width, Element.nodes, Element.records] <;> simp <;> omega

theorem insert_clean_node (c : Cursor) (left right : List Element) (w : Nat) :
    let a := traverse c (left ++ right)
    let b := traverse c (left ++ .node w 0 :: right)
    b.childIndex = a.childIndex + 1 ∧ b.byteStart = a.byteStart + w ∧
    b.nodeOrdinal = a.nodeOrdinal + 1 ∧ b.recordOrdinal = a.recordOrdinal := by
  simp only [counters_exact, List.length_append, List.length_cons,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    Element.width, Element.nodes, Element.records] <;> simp <;> omega

/-- An existing earlier node can change the number of emitted records without
changing that node's physical width or count as a direct root child. -/
theorem record_change_only (c : Cursor) (left right : List Element) (w r bump : Nat) :
    let a := traverse c (left ++ .node w r :: right)
    let b := traverse c (left ++ .node w (r+bump) :: right)
    b.childIndex = a.childIndex ∧ b.byteStart = a.byteStart ∧
    b.nodeOrdinal = a.nodeOrdinal ∧ b.recordOrdinal = a.recordOrdinal + bump := by
  simp only [counters_exact, List.length_append, List.length_cons,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    Element.width, Element.nodes, Element.records] <;> simp <;> omega

/-- Ordinary direct-root missing/invalid/error diagnostics use the parent
frame's owner, while the special depth branch uses the child owner. -/
inductive Mode where
  | ordinary | depthLimited
  deriving DecidableEq

def reportOwner (mode : Mode) (parent child : Option Nat) : Option Nat :=
  match mode with
  | .ordinary => parent
  | .depthLimited => child

theorem root_report_owner_differs (ord : Nat) :
    reportOwner .ordinary none (some ord) = none ∧
    reportOwner .depthLimited none (some ord) = some ord := ⟨rfl,rfl⟩

theorem inherited_report_owner_agrees (ord : Nat) (mode : Mode) :
    reportOwner mode (some ord) (some ord) = some ord := by cases mode <;> rfl

#print axioms counters_exact
#print axioms insert_clean_token
#print axioms insert_clean_node
#print axioms record_change_only
#print axioms root_report_owner_differs
#print axioms inherited_report_owner_agrees
end Dots.I137.C664.Counters
