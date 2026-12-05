import PhysicalOrder659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C659

def rekey659 (move : FileSite → FileSite) : RowKey → RowKey
  | .seed s => .seed (move s)
  | .copiedSource s => .copiedSource (move s)
  | .argument s => .argument (move s)
  | .head s => .head (move s)
  | .binder s => .binder (move s)

def headSites659 (h : HeadRead) : FileSite × FileSite := (h.headerSite,h.binderSite)

def movedHeadSites659 (move : FileSite → FileSite) (h : HeadRead) : FileSite × FileSite :=
  (move h.headerSite,move h.binderSite)

/-- Relocation separately identifies the three incoming sites and
matches *pairs* of head/binder sites in both directions. Equal counts,
or separate sets of head and binder positions, are not enough. -/
structure RowRelocation659 (p q : InputRead) (move : FileSite → FileSite) : Prop where
  seedSite : move p.argument.callbackSite = q.argument.callbackSite
  copySite : move p.argument.constructorSite = q.argument.constructorSite
  actualSite : move p.argument.argumentSite = q.argument.argumentSite
  seedValue : p.argument.body.seed = q.argument.body.seed
  complete : ∀ sites, sites ∈ p.loaded.map (movedHeadSites659 move) ↔
    sites ∈ q.loaded.map headSites659

theorem relocated_roster_models659 {p q : InputRead} {move : FileSite → FileSite}
    (matchSites : RowRelocation659 p q move) (v : GlobalRows) :
    SourceRosterRows p (v ∘ rekey659 move) ↔ SourceRosterRows q v := by
  have source : sourceTriplet p.argument (v ∘ rekey659 move) ↔
      sourceTriplet q.argument v := by
    simp only [sourceTriplet,Function.comp_apply,rekey659,matchSites.seedSite,
      matchSites.copySite,matchSites.actualSite,matchSites.seedValue]
  rw [SourceRosterRows,SourceRosterRows,source]
  refine and_congr_right fun _ => ?_
  constructor
  · intro checks h hh
    have listed := (matchSites.complete (headSites659 h)).mpr
      (List.mem_map_of_mem hh)
    obtain ⟨g,gg,hg⟩ := List.mem_map.mp listed
    have a := congrArg Prod.fst hg
    have b := congrArg Prod.snd hg
    change move g.headerSite = h.headerSite at a
    change move g.binderSite = h.binderSite at b
    simpa only [Function.comp_apply,rekey659,matchSites.actualSite,a,b] using checks g gg
  · intro checks h hh
    have listed := (matchSites.complete (movedHeadSites659 move h)).mp
      (List.mem_map_of_mem hh)
    obtain ⟨g,gg,hg⟩ := List.mem_map.mp listed
    have a := congrArg Prod.fst hg
    have b := congrArg Prod.snd hg
    change g.headerSite = move h.headerSite at a
    change g.binderSite = move h.binderSite at b
    simpa only [Function.comp_apply,rekey659,matchSites.actualSite,a,b] using checks g gg

/-- If original checks report these two rosters, model transport is
exact at the authenticated graph interface as well as in the source relation. -/
theorem checked_graph_models_relocate659
    {xf yf : List OriginalFile} {x y : OriginalOccurrence} {g h : SharedGraph}
    {p q : InputRead} {move : FileSite → FileSite}
    (origP : SourceIngress xf x p) (origQ : SourceIngress yf y q)
    (gx : GraphWritten xf x g) (gy : GraphWritten yf y h)
    (m : RowRelocation659 p q move) (v : GlobalRows) :
    ((v ∘ rekey659 move) (.seed p.argument.callbackSite) = p.argument.body.seed ∧
       GlobalModel g.flows (v ∘ rekey659 move)) ↔
      (v (.seed q.argument.callbackSite) = q.argument.body.seed ∧ GlobalModel h.flows v) := by
  obtain ⟨p',rp,_,gp⟩ := written_graph_preserves_order659 gx
  obtain ⟨q',rq,_,gq⟩ := written_graph_preserves_order659 gy
  have sameP : p' = p := Option.some.inj
    (((source_ingress_exact _ _ _).mpr rp).symm.trans ((source_ingress_exact _ _ _).mpr origP))
  have sameQ : q' = q := Option.some.inj
    (((source_ingress_exact _ _ _).mpr rq).symm.trans ((source_ingress_exact _ _ _).mpr origQ))
  subst p' q'
  rw [gp,gq,← roster_model_exact,← roster_model_exact]
  exact relocated_roster_models659 m v

theorem rekey_inverse659 (move back : FileSite → FileSite)
    (undo : Function.LeftInverse back move) : Function.LeftInverse (rekey659 back) (rekey659 move) := by
  intro k
  have pointwise : ∀ s, back (move s) = s := undo
  cases k <;> simp only [rekey659,pointwise]

/-- The extra inverse data produces an actual isomorphism of all row
assignments, not only preservation in one direction. -/
theorem relocated_roster_model_bijection659 {p q : InputRead}
    {move back : FileSite → FileSite} (m : RowRelocation659 p q move)
    (left : Function.LeftInverse back move) (right : Function.LeftInverse move back) :
    (∀ v, SourceRosterRows q v ↔ SourceRosterRows p (v ∘ rekey659 move)) ∧
    (∀ u : GlobalRows, (u ∘ rekey659 back) ∘ rekey659 move = u) ∧
    (∀ v : GlobalRows, (v ∘ rekey659 move) ∘ rekey659 back = v) := by
  refine ⟨fun v => (relocated_roster_models659 m v).symm,?_,?_⟩
  · intro u
    funext k
    exact congrArg u (rekey_inverse659 move back left k)
  · intro v
    funext k
    exact congrArg v (rekey_inverse659 back move right k)

#print axioms relocated_roster_models659
#print axioms checked_graph_models_relocate659
#print axioms relocated_roster_model_bijection659
end C659
