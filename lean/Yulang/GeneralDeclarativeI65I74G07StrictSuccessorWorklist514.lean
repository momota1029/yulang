import Yulang.GeneralDeclarativeI65I74G07FullSccC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk run run_exact)
open FiniteWorklist (Path)

def liftedOutgoing514 (next : Nat → List Nat) (start : Nat) (u : Option Nat) : List (Option Nat) :=
  (next (u.getD start)).map some

private theorem lifted_outgoing_has_exact_membership514
    (next : Nat → List Nat) (g : Graph) (correct : ∀ a b, b ∈ next a ↔ g a b = true)
    (start : Nat) (u v : Option Nat) :
    v ∈ liftedOutgoing514 next start u ↔ ∃ b, v = some b ∧ g (u.getD start) b = true := by
  simp only [liftedOutgoing514,List.mem_map,correct]
  exact ⟨fun ⟨b,h,eq⟩ => ⟨b,eq.symm,h⟩,fun ⟨b,eq,h⟩ => ⟨b,h,eq.symm⟩⟩

private theorem strict_callback_paths_have_the_original_meaning514
    (next : Nat → List Nat) (g : Graph) (correct : ∀ a b, b ∈ next a ↔ g a b = true)
    (a b : Nat) :
    Path (liftedOutgoing514 next a) none (some b) ↔ Walk g a b := by
  have forward {u v : Option Nat} (p : Path (liftedOutgoing514 next a) u v) :
      u = v ∨ Walk g (u.getD a) (v.getD a) := by
    induction p with
    | nil _ => exact .inl rfl
    | cons e _ ih =>
      obtain ⟨k,hk,edge⟩ := (lifted_outgoing_has_exact_membership514 next g correct a _ _).mp e
      rw [hk] at ih
      rcases ih with eq|suffix
      · rw [← eq]
        exact .inr (.step edge)
      · exact .inr (.along (.step edge) suffix)
  have backward {x y : Nat} (p : Walk g x y) :
      ∀ u : Option Nat, u.getD a = x → Path (liftedOutgoing514 next a) u (some y) := by
    induction p with
    | step e =>
      intro u value
      refine .cons ((lifted_outgoing_has_exact_membership514 next g correct a u (some _)).mpr ⟨_,rfl,?_⟩) (.nil _)
      simpa only [value] using e
    | along _ _ first rest =>
      intro u value
      exact (first u value).append (rest (some _) rfl)
  exact ⟨fun p => (forward p).resolve_left (by simp),fun p => backward p none rfl⟩

def strictSuccessorReach514 (pool : List Nat) (next : Nat → List Nat) (start : Nat) : List (Option Nat) :=
  FiniteWorklist.reachable (liftedOutgoing514 next start) (strictWorklistScope514 pool).length none

theorem for_any_exact_outgoing_callback_the_strict_worklist_reads_the_old_graph514
    (pool : List Nat) (next : Nat → List Nat) (g : Graph)
    (support : Contained g pool) (correct : ∀ a b, b ∈ next a ↔ g a b = true) (a b : Nat) :
    (some b ∈ strictSuccessorReach514 pool next a) ↔ run pool g a b = true := by
  have closed : FiniteWorklistRelative269.Closed (liftedOutgoing514 next a) (strictWorklistScope514 pool) := by
    intro u _ v seen
    obtain ⟨x,rfl,edge⟩ := (lifted_outgoing_has_exact_membership514 next g correct a u v).mp seen
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_eraseDups.mpr (support _ _ edge).2,rfl⟩)
  rw [strictSuccessorReach514,FiniteWorklistRelative269.reachable_exact _ _ closed _ _ (by exact List.mem_cons_self),
    strict_callback_paths_have_the_original_meaning514 _ _ correct,run_exact support]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
