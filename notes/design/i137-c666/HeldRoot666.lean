import OwnerShape666
import Yulang.I137C662Observer

namespace Dots.I137.C666.HeldRoot
open OwnerShape RootOrdinal

/-- The root's physical children and projected recoveries belong to a single
supplied observation. The value does not authenticate that assumption. -/
inductive Entry where
  | token
  | node (marked : Bool) (tree : Tree)
  deriving Repr

def mark : Entry → RootChild
  | .token => .token
  | .node b _ => .node b

def observeSpan (span : OwnerShape.Span) : I137Observer662.Span :=
  ⟨span.lo,span.hi⟩

def checked (entries : List Entry) (recovery : Option (List I137Observer662.Recovery))
    (win : OwnerShape.Span) : Option Triple := do
  let (raw,rank) ← select (entries.map mark)
  match entries[raw]? with
  | some (.node true owner) =>
    if I137Observer662.recoverySafe recovery (observeSpan win) rank then inspect owner win else none
  | _ => none

/-- Independent written guards on the held CST. Unique marked position,
node-only earlier rank, direct three-child shape, and recovery exclusion
are all necessary, including a known recovery projection. -/
def Witness (entries : List Entry) (recovery : Option (List I137Observer662.Recovery))
    (win : OwnerShape.Span) (triple : Triple) : Prop :=
  ∃ raw rank owner, entries[raw]? = some (.node true owner) ∧
    (∀ other, Marked (entries.map mark) other → other = raw) ∧
    rank = nodeCount (((entries.map mark).map isNode).take raw) ∧
    (∃ bodySpan chainSpan innerSpan recvChildren fieldChildren argChildren,
      ExactBody owner (.node .bindingBody bodySpan [
        .node .chain chainSpan [
          .node .paren triple.receiver recvChildren,.node .field triple.field fieldChildren,
          .node .argument triple.argument [.node .chain innerSpan [.node .paren triple.argument argChildren]]
        ]
      ]) ∧ Inside win triple) ∧
    I137Observer662.RecoveryFree recovery (observeSpan win) rank

theorem checked_exact (entries : List Entry) (recovery : Option (List I137Observer662.Recovery))
    (win : OwnerShape.Span) (triple : Triple) :
    checked entries recovery win = some triple ↔ Witness entries recovery win triple := by
  constructor
  · intro h
    unfold checked at h
    cases hs : select (entries.map mark) with
    | none => simp [hs] at h
    | some hit =>
      obtain ⟨raw,rank⟩ := hit
      rw [hs] at h
      dsimp at h
      split at h
      · rename_i owner original
        split at h
        · rename_i safe
          have selected := (selection_exact_unique_mark _ _ _).mp hs
          exact ⟨raw,rank,owner,original,selected.2.1,selected.2.2,
            (inspect_shape_exact _ _ _).mp h,
            (I137Observer662.recovery_safe_iff _ _ _).mp safe⟩
        · contradiction
      · contradiction
  · rintro ⟨raw,rank,owner,en,only,count,written,free⟩
    have marked : Marked (entries.map mark) raw := by
      simp [Marked,List.getElem?_map,en,mark]
    have hs := (selection_exact_unique_mark _ raw rank).mpr ⟨marked,only,count⟩
    have recover := (I137Observer662.recovery_safe_iff _ _ _).mpr free
    have shape := (inspect_shape_exact _ _ _).mpr written
    unfold checked
    rw [hs]
    dsimp
    rw [en]
    simp [recover,shape]

#print axioms checked_exact

end Dots.I137.C666.HeldRoot
