import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Goal629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121GraphProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
set_option linter.unusedSimpArgs false
open SurfaceA1Goal570 (receiverType itemType returned rhsType)

def exactGraph (f : Source) (round : Nat) : I121.FreshGraph :=
  {I121.expectedGraph (recView f) round with
    fieldSite := fieldSite f, recCallSite := recCallSite f}

theorem fresh_graph_def (f : Source) (r : I121.FreshRead) :
    fresh f r = some (exactGraph f r.round) := by
  simp [fresh,I121.actual_fresh_graph_is_the_written_shape,exactGraph]

theorem composed_fresh_graph_exact (f : Source) (r : I121.FreshRead) (h : r.round = 1) :
    ∃ g, fresh f r = some g ∧ ExactFreshGraph f g := by
  refine ⟨exactGraph f 1,by rw [fresh_graph_def,h],rfl,rfl,?_⟩
  change I121.ExactGraph (recView f) (I121.expectedGraph (recView f) 1)
  exact I121.expected_graph_exact _

def CurrentPrincipalView (f : Source) (r : I121.FreshRead) (g : I121.FreshGraph) : Prop :=
  r.round = 1 ∧ fresh f r = some g

def PerModelReturn (f : Source) (n : Nat) : Prop :=
  ∀ r g, CurrentPrincipalView f r g → ∃ path, I121.IsReturn g.edges n path

def CommonReturn (f : Source) (n : Nat) : Prop :=
  ∃ path, ∀ r g, CurrentPrincipalView f r g → I121.IsReturn g.edges n path

/-- Quantifier orders agree on the actual freshly computed principal
graphs of the combined source, not on arbitrary assignments of the
unsaturated bounds. The new output receipt is not a graph edge. -/
theorem k2_readings_agree_on_the_composed_fresh_principal_fragment (f : Source) (n : Nat)
    (r₀ : I121.FreshRead) (h : r₀.round = 1) :
    PerModelReturn f n ↔ CommonReturn f n := by
  constructor
  · intro per
    have here : CurrentPrincipalView f r₀ (exactGraph f 1) :=
      ⟨h,by rw [fresh_graph_def,h]⟩
    obtain ⟨p,ret⟩ := per _ _ here
    refine ⟨p,fun r g hg => ?_⟩
    obtain ⟨rr, hh⟩ := hg
    rw [fresh_graph_def,rr] at hh
    exact (Option.some.inj hh) ▸ ret
  · rintro ⟨p,hp⟩ r g hg
    exact ⟨p,hp r g hg⟩

theorem actual_item_has_the_genuine_return (f : Source) (r : I121.FreshRead)
    (g : I121.FreshGraph) (h : fresh f r = some g) :
    I121.IsReturn g.edges (returned f.recRow) [I121.returnEdge (recView f)] := by
  rw [fresh_graph_def] at h
  have eq := Option.some.inj h
  subst g
  simpa [exactGraph,recView,Source.recRow,Source.consumerRow,I121.Document.recRow,
    I121.Document.consumerRow,I121.Document.producerRow] using
    I121.written_item_has_its_one_edge_return _ _ _ (I121.actual_fresh_graph_is_the_written_shape (recView f) r)

theorem outer_capture_has_no_return (f : Source) (r : I121.FreshRead)
    (g : I121.FreshGraph) (h : fresh f r = some g) :
    ¬ ∃ path, I121.IsReturn g.edges (receiverType f.consumerRow) path := by
  rw [fresh_graph_def] at h
  have eq := Option.some.inj h
  subst g
  simpa [exactGraph,recView,Source.recRow,Source.consumerRow,I121.Document.recRow,
    I121.Document.consumerRow,I121.Document.producerRow] using
    I121.outer_root_is_not_on_any_return _ _ _ (I121.actual_fresh_graph_is_the_written_shape (recView f) r)

theorem raw_rhs_bound_has_no_reverse_in_composition (f : Source) (r : I121.FreshRead)
    (g : I121.FreshGraph) (h : fresh f r = some g) :
    (returned f.recRow,rhsType f.recRow) ∉ g.rawIntervals := by
  rw [fresh_graph_def] at h
  have eq := Option.some.inj h
  subst g
  simpa [exactGraph,recView,Source.recRow,Source.consumerRow,I121.Document.recRow,
    I121.Document.consumerRow,I121.Document.producerRow] using
    I121.no_raw_alias_from_the_rhs_bound _ _ _ (I121.actual_fresh_graph_is_the_written_shape (recView f) r)

theorem generated_output_has_no_fresh_edge (f : Source) (r : I121.FreshRead)
    (g : I121.FreshGraph) (h : fresh f r = some g) (i : Nat) :
    ∀ e ∈ g.edges ++ g.rawEdges, e.src ≠ gen f.size i ∧ e.target ≠ gen f.size i := by
  rw [fresh_graph_def] at h
  have eq := Option.some.inj h
  subst g
  intro e he
  simp [exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge] at he
  rcases he with e | e | e | e | e <;> subst_vars <;>
    simp [recView,gen,Source.size,Source.recRow,Source.consumerRow,
      I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,
      receiverType,itemType,returned,rhsType] <;> omega

theorem directed_evidence_cannot_fill_a_fresh_slot (s : Assignment) (a b : Nat) :
    solveSingleGround s ⟨a,b,.lower⟩ = none ∧ solveSingleGround s ⟨a,b,.upper⟩ = none := by
  simp [solveSingleGround]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
