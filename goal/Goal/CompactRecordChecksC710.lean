import Goal.CompactModelSearch
import Goal.RecordCoherence

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CompactRecordChecksC710

open TypeRelabel FiniteModelSearch CompactModelSearch GroundCheck

private theorem nodes_pos {p : Polarity} (t : Ty Empty p) : 0 < nodeCount t := by
  cases t <;> simp [nodeCount] <;> omega

theorem supports_two_nodes (p : MonoTy) (small : nodeCount p ≤ 2) :
    RecordCoherence.supportedPrepared p = true := by
  cases p <;> try rfl
  case param i => exact nomatch i
  case arrow a b =>
    have l := nodes_pos a
    have r := nodes_pos b
    simp only [nodeCount] at small
    omega
  case union a b =>
    have l := nodes_pos a
    have r := nodes_pos b
    simp only [nodeCount] at small
    omega
  case record fs =>
    cases fs with
    | nil => rfl
    | cons key value rest =>
      have h := nodes_pos value
      simp only [nodeCount,fieldCount] at small
      omega

def checks (s : Scheme) : Bool :=
  search (compact s) 2 (RecordCoherence.verify (compact s))

theorem exact_for_accepts_packets (s : Scheme)
    (noSubtyping : ∀ b ∈ s.bounds, ∃ p d, b = .accepts p d) :
    checks s = true ↔ ∃ a : Lexical.Assignment s.parameters, Model s a ∧ Small a 2 := by
  apply compact_search_exact
  intro a small _
  apply RecordCoherence.verify_exact
  · intro i; exact supports_two_nodes _ (small .producer i)
  · intro b used
    obtain ⟨raw,old,rfl⟩ := List.mem_map.mp used
    obtain ⟨p,d,rfl⟩ := noSubtyping raw old
    exact True.intro

def emptyRecordPacket : Scheme :=
  ⟨1,[.accepts (.record .nil) (.param 0),.accepts (.param 0) (.record .nil)],.param 0⟩

def hugeNamedPacket : Scheme :=
  ⟨1,[.accepts (.nominal 1200000075794) (.param 0),
      .accepts (.param 0) (.nominal 1200000075794)],.param 0⟩

#guard checks emptyRecordPacket
#guard checks hugeNamedPacket

theorem empty_record_has_size_two_model :
    ∃ a : Lexical.Assignment 1, Model emptyRecordPacket a ∧ Small a 2 := by
  let a : Lexical.Assignment 1 := fun _ _ => .record .nil
  refine ⟨a,⟨fun _ => PolarView.demandView_guarantees (.record .nil : MonoTy),?_⟩,?_⟩
  · intro bound member
    rcases List.mem_cons.mp member with rfl | rest
    · exact (GroundCheck.accepts_iff (.record .nil) (.record .nil)).mp rfl
    · rcases List.mem_cons.mp rest with rfl | no
      · exact (GroundCheck.accepts_iff (.record .nil) (.record .nil)).mp rfl
      · contradiction
  · intro p i
    exact Nat.le_refl 2

#print axioms exact_for_accepts_packets
#print axioms empty_record_has_size_two_model
end Yulang.Goal.CompactRecordChecksC710
