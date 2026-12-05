import SharedGraph659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C659

/-- A roster permutation is about the very same file-qualified endpoints,
not a claim that relocating text preserves coordinates. The packet
retains the order but the model set only depends on the edges present. -/
theorem roster_permutation_preserves_edges659 (p q : InputRead)
    (a : p.argument = q.argument) (heads : p.loaded.Perm q.loaded)
    (e : RowKey × RowKey) : e ∈ rosterFlows p ↔ e ∈ rosterFlows q := by
  unfold rosterFlows
  rw [a]
  simp only [List.mem_append,List.mem_flatMap]
  constructor
  · rintro (common|⟨h,mem,edge⟩)
    · exact Or.inl common
    · exact Or.inr ⟨h,heads.mem_iff.mp mem,edge⟩
  · rintro (common|⟨h,mem,edge⟩)
    · exact Or.inl common
    · exact Or.inr ⟨h,heads.mem_iff.mpr mem,edge⟩

theorem roster_permutation_preserves_models659 (p q : InputRead)
    (a : p.argument = q.argument) (heads : p.loaded.Perm q.loaded)
    (r : GlobalRows) : GlobalModel (rosterFlows p) r ↔ GlobalModel (rosterFlows q) r := by
  constructor
  · intro m e he
    exact m e ((roster_permutation_preserves_edges659 p q a heads e).mpr he)
  · intro m e he
    exact m e ((roster_permutation_preserves_edges659 p q a heads e).mp he)

theorem authenticated_permutation_preserves_joint_row_models659
    {xf yf : List OriginalFile} {x y : OriginalOccurrence} {g h : SharedGraph}
    {p q : InputRead}
    (origP : SourceIngress xf x p) (origQ : SourceIngress yf y q)
    (gx : checkGraph xf x g = true) (gy : checkGraph yf y h = true)
    (args : p.argument = q.argument) (heads : p.loaded.Perm q.loaded) :
    ∀ r, (r (.seed p.argument.callbackSite) = p.argument.body.seed ∧ GlobalModel g.flows r) ↔
      (r (.seed q.argument.callbackSite) = q.argument.body.seed ∧ GlobalModel h.flows r) := by
  obtain ⟨p',writtenP,_,px⟩ := written_graph_preserves_order659 ((checked_graph_exact659 _ _ _).mp gx)
  obtain ⟨q',writtenQ,_,qy⟩ := written_graph_preserves_order659 ((checked_graph_exact659 _ _ _).mp gy)
  have sameP : p' = p := Option.some.inj
    (((source_ingress_exact _ _ _).mpr writtenP).symm.trans ((source_ingress_exact _ _ _).mpr origP))
  have sameQ : q' = q := Option.some.inj
    (((source_ingress_exact _ _ _).mpr writtenQ).symm.trans ((source_ingress_exact _ _ _).mpr origQ))
  subst p' q'
  intro r
  rw [px,qy,roster_permutation_preserves_models659 p q args heads r]
  rw [args]

#print axioms roster_permutation_preserves_edges659
#print axioms roster_permutation_preserves_models659
#print axioms authenticated_permutation_preserves_joint_row_models659
end C659
