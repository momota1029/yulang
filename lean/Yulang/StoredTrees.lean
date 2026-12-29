import Yulang.TaggedRows

/-!
# A recursive family as one stored item (§4.1, §4b.1, §6.5)

An immutable table indexed by a root and a handle gives a constructor and
its already decoded payload. A list packet can copy just the handle. The
receiving field has its own declaration and table. Test agreement for all
possible stores, even if the current list has never produced a child.

The inner tree codec, immutability of its entries, table construction,
and preservation of slot identities by register allocation are premises.
-/
namespace Yulang.StoredTrees
open CaseValues

structure Family where
  owner : Nat
  root : Nat

variable {F : Type}

abbrev Store (F : Type) := Nat → Nat → Option (Nat × Value F)

def Family.openAt (a : Family) (s : Store F) (h : Nat) : Option (Value F) :=
  (s a.root h).map fun (tag, v) => .nominal a.owner tag v

def check (declared : Nat) (a b : Family) : Bool :=
  a.owner == declared && b.owner == declared && a.root == b.root

theorem check_iff (declared : Nat) (a b : Family) :
    check declared a b = true ↔
      a.owner = declared ∧ b.owner = declared ∧ a.root = b.root := by
  simp [check, and_assoc]

/-- Replaying a handle is valid exactly when any source entry can be
read as the same declared constructor from both holders of that handle. -/
def Preserves (F : Type) (declared : Nat) (a b : Family) :=
  ∀ (s : Store F) h tag x, s a.root h = some (tag, x) →
    a.openAt s h = some (.nominal declared tag x) ∧ b.openAt s h = some (.nominal declared tag x)

theorem exact (declared : Nat) (a b : Family) :
    check declared a b = true ↔ Preserves F declared a b := by
  rw [check_iff]
  constructor
  · rintro ⟨ha, hb, e⟩ s h tag x entry
    simp [Family.openAt, ← e, entry, ha, hb]
  · intro reads
    let s : Store F := fun r _ => if r = a.root then some (0, .record []) else none
    obtain ⟨left, right⟩ := reads s 0 0 (.record []) (by simp [s])
    by_cases e : b.root = a.root
    · simp [Family.openAt, e, s] at left right
      exact ⟨left, right, e.symm⟩
    · simp [Family.openAt, s, e] at right

/-- An entry can be copied through many lists, provided each receiver
uses the same family. This allows a fold to reuse a previously saved item. -/
theorem compose {n : Nat} {a b c : Family}
    (ab : check n a b = true) (bc : check n b c = true) : check n a c = true := by
  obtain ⟨ha, _, e⟩ := (check_iff ..).mp ab
  obtain ⟨_, hc, f⟩ := (check_iff ..).mp bc
  exact (check_iff ..).mpr ⟨ha, hc, e.trans f⟩

theorem traverse {declared : Nat} {a b : Family} (ok : check declared a b = true)
    (s : Store F) (handles : List Nat) :
    handles.mapM (a.openAt s) = handles.mapM (b.openAt s) := by
  obtain ⟨ha, hb, e⟩ := (check_iff ..).mp ok
  have same : a.openAt s = b.openAt s := by
    funext h
    simp [Family.openAt, e, ha, hb]
  rw [same]

/-- A list of handle packets never loses the nominal declaration, even
under option wrappers or after new outer recipes have been appended. -/
theorem packet {declared : Nat} {a b : Family} (ok : check declared a b = true)
    (s : Store F) (h tag : Nat) (payload : Value F) (entry : s a.root h = some (tag, payload))
    (table extra : List TaggedRows.Recipe) (i : Nat) (path : List TaggedRows.Key)
    (atIndex : table[i]? = some ⟨path, some b.root⟩) :
    (b.openAt s h).bind (fun v => TaggedRows.read (table ++ extra) i (some (a.root, v))) =
      some (TaggedRows.enclose path (.nominal declared tag payload)) := by
  have opened := ((exact (F := F) ..).mp ok s h tag payload entry).2
  have e := ((check_iff ..).mp ok).2.2
  rw [opened]
  exact TaggedRows.stable table extra i _ _ ((TaggedRows.read_iff ..).mpr
    ⟨_, atIndex, congrArg some e.symm, rfl⟩)

end Yulang.StoredTrees
