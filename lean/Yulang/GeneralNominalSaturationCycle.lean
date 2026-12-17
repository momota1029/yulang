import Yulang.GeneralNominalSaturationEvidence
import Yulang.GeneralNominalProgressObstruction

/-!
# The nominal self argument prevents actual saturation

The recursive declaration is Checked. Its checked source slot denotes a
regular nominal value with itself as explicit type argument. We follow
all legal updates from that initial state, including refresh. Every
installation makes a fresh occurrence of precisely the same demand.
Consequently there is no reachable halt and no finite progress basis.

This is a counterexample on the current abstract state space. It does
not assert that a parsed source program gives rise to this snapshot.
-/
namespace Yulang.GeneralNominalSaturationCycle

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationJournal
open GeneralNominalSaturationEvidence (Final Coherent coherent_of_unique_role)
open GeneralDeclarationExamples (roles constructors display display_checked)
open GeneralNominalProgressObstruction (registry registry_checked root next context model state_models)
open GeneralNominalDemandMerging (pointSite)
open GeneralNominalRecursiveCandidates (Context Prepared Survivor BranchModels arguments report)
open GeneralNominalRecursiveInspection (bindings selfChecks)
open GeneralNominalUnaryCaptureFacts (captured report_exact)
open GeneralNominalAllocation (origin)
open GeneralNominalIdentities (source)
open GeneralNominalLocalBoundary (Local recursiveFields)

private def loop {n} (x : Fin n) : GeneralNominalState.Descriptor n :=
  ⟨0,⟨[.type],0⟩,[.type (x,x)],rfl⟩

private structure Snapshot (c : Context) (x : Fin c.state.base.slots) : Prop where
  catalog : c.state.constructors = constructors
  interpretation : c.interpretation = GeneralNominalExamples.interpretation
  seed : c.state.seed = context.state.seed
  original : c.state.base.source x = 0
  recorded : c.state.nominals x = some (loop x)
  clean : ∀ key, source c.state.seed key ∈ GeneralNominalState.sources c.state → key ∈ c.state.allocated

private structure Invariant (s : State roles) : Prop where
  shape : ∃ x, Snapshot s.context x
  models : Models s model
  sites : ∀ site ∈ s.sites, ∃ i, site = pointSite (root i)
  packets : ∀ p ∈ s.packets, Direct p

variable {c : Context} {x : Fin c.state.base.slots} {s : State roles}

private theorem query (snap : Snapshot c x) :
    GeneralNominalInspection.queries c.state c.interpretation display =
      [.nominal 0 [.variables [0]]] := by
  unfold GeneralNominalInspection.queries
  rw [snap.interpretation,snap.catalog]
  simp [Declaration.normalHead,GeneralDeclarationPatterns.normalizeArgs,GeneralDeclarationPatterns.normalize,
    GeneralNominalInspection.translate,GeneralNominalExamples.interpretation]

private theorem located (snap : Snapshot c x) (i : Nat) :
    arguments c (root i) = some [(x,x)] := by
  have found := (GeneralDictionaryBinderLocations.sourceSlot_exact c.state.base 0 x).mpr snap.original
  change GeneralCandidateBoundaryParts.locate c.state.base [(0,0)] = _
  simp [GeneralCandidateBoundaryParts.locate,found]

private theorem calculated (snap : Snapshot c x) :
    report c display [(x,x)] = captured c.state x 0 0 (x,x) :=
  report_exact c display x (loop x) snap.recorded 0 (x,x) rfl (query snap)

private def entry (c : Context) (x : Fin c.state.base.slots) (i : Nat) : Packet roles :=
  ⟨registry,c,pointSite (root i),display,display_checked,[(x,x)]⟩

private theorem children (snap : Snapshot c x) (i : Nat) :
    (entry c x i).children = [root (next i)] := by
  unfold Packet.children Packet.bindings
  simp only [entry,pointSite,calculated snap,bindings,captured,List.map_cons,List.map_nil,snap.original]
  unfold GeneralNominalAllocation.children GeneralDictionaryEmissionPlans.children
    GeneralCanonicalChildOrder.canonicalEmit
  simp only [GeneralCanonicalChildOrder.canonicalDeclaration,GeneralCanonicalChildOrder.canonicalRequirements,
    List.mergeSort_singleton]
  simp [GeneralDeclarationDemands.emitAll,GeneralDeclarationDemands.emit,GeneralDictionaryEmissionPlans.occurrence,
    GeneralDeclarationDemands.childDemand,GeneralDeclarationDemands.inputInterval,GeneralNominalAllocation.frame,
    GeneralNominalAllocation.capture,GeneralNominalAllocation.occurrences,GeneralDeclarationPatterns.normalize,
    GeneralNominalAllocation.source,root,next,snap.seed]

private theorem direct (snap : Snapshot c x) (i : Nat) : Direct (entry c x i) := by
  have schema := GeneralNominalRecursiveExamples.display_schema registry c (root i) rfl
    display_checked [(x,x)]
  unfold Direct
  dsimp only [entry,pointSite]
  rw [schema,calculated snap]
  refine ⟨rfl,rfl,?_,?_⟩
  · intro anchor member
    have same := List.mem_singleton.mp member
    subst anchor
    exact ⟨x,loop x,0,snap.recorded,rfl,rfl⟩
  · intro first one last two _ ref seen
    have f := List.mem_singleton.mp one
    have l := List.mem_singleton.mp two
    subst first
    subst last
    have equal := Option.some.inj seen
    subst ref
    exact ⟨⟨x,loop x,0,snap.recorded,rfl,rfl⟩,fun _ found => Option.some.inj found⟩

private theorem holds (snap : Snapshot c x) (valid : GeneralNominalState.Models c.state model)
    (i : Nat) : (entry c x i).Holds model := by
  have privateModel := GeneralNominalUnaryCaptureFacts.private_models c registry (root i) display
    x (loop x) snap.recorded 0 rfl (x,x) rfl (query snap) model valid
  have schema := GeneralNominalRecursiveExamples.display_schema registry c (root i) rfl
    display_checked [(x,x)]
  change BranchModels registry c (root i) display display_checked [(x,x)] model
  refine ⟨privateModel.1,privateModel.2,?_⟩
  rw [schema]
  exact GeneralNominalMaterialization.empty_models ..

private theorem prepared (snap : Snapshot c x) (valid : GeneralNominalState.Models c.state model) (i : Nat) :
    Prepared registry c (root i) display display_checked := by
  have present : 0 ∈ GeneralNominalState.sources c.state :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨x,snap.original⟩)))
  refine ⟨?_,⟨fun _ => ⟨present,present⟩,by intro _ member; cases member⟩,
    fun key _ => snap.clean key,[(x,x)],located snap i,?_,?_,model,holds snap valid i⟩
  · refine ⟨snap.catalog.symm,?_⟩
    rw [snap.interpretation]
    intro name primitive recorded
    by_cases two : name = 2
    · subst name
      have same : GeneralCandidateInspection.Primitive.scalar .int = primitive := Option.some.inj recorded
      subst primitive
      exact ⟨⟨[],2⟩,rfl,rfl⟩
    · simp [two] at recorded
  · rw [calculated snap]
    exact ⟨rfl,rfl,rfl⟩
  · refine ⟨(by intro _ member; cases member),?_⟩
    rw [GeneralNominalRecursiveExamples.display_schema registry c (root i) rfl display_checked [(x,x)]]

private theorem selected (snap : Snapshot c x) (valid : GeneralNominalState.Models c.state model) (i : Nat) :
    Local (recursiveFields roles) registry c (root i) (.selected 1 [root (next i)]) := by
  have ready : ¬ GeneralNominalState.RootPending c.state (root i).demand := by
    rintro ⟨index,unknown⟩
    exact unknown ⟨x,snap.original,Or.inr ⟨_,snap.recorded⟩⟩
  have survives : Survivor registry c (root i) 1 [root (next i)] :=
    ⟨ready,display,.head _,display_checked,rfl,rfl,_,located snap i,prepared snap valid i,(children snap i).symm⟩
  have acyclic := GeneralNominalMixedRecurrence.nominal_not_recursive c.state x (loop x) snap.recorded
  refine .selected ⟨ready,?_,?_,?_⟩ ⟨survives,?_⟩
  · rintro ⟨_,_,_,slot,equal,cycle⟩
    have same := c.state.base.source_injective (equal.trans snap.original.symm)
    subst slot
    exact acyclic cycle
  · rintro ⟨_,decl,visible,_,_,_,bounds,found,visited,member,cycle⟩
    have same := List.mem_singleton.mp visible
    subst decl
    have same := Option.some.inj (found.symm.trans (located snap i))
    subst bounds
    rw [calculated snap] at member
    have same := List.mem_singleton.mp member
    subst visited
    exact acyclic cycle
  · rintro ⟨_,decl,visible,_,_,_,failed⟩
    have same := List.mem_singleton.mp visible
    subst decl
    exact failed (prepared snap valid i)
  · intro key cs candidate
    have original := candidate
    obtain ⟨_,decl,visible,_,id,_⟩ := candidate
    have same := List.mem_singleton.mp visible
    subst decl
    have same : key = 1 := id.symm
    subst key
    exact ⟨rfl,GeneralNominalRecursiveCandidates.survivor_children_functional
      _ registry_checked _ _ _ _ _ original survives⟩

private theorem after_install (snap : Snapshot c x) (i : Nat) :
    Snapshot (entry c x i).privateContext x := by
  refine ⟨snap.catalog,snap.interpretation,snap.seed,snap.original,snap.recorded,?_⟩
  intro key present
  have ne : source c.state.seed key ≠ 0 := by
    have h := GeneralNominalIdentities.source_above_seed c.state.seed key
    omega
  change source c.state.seed key ∈ GeneralNominalState.sources
    (GeneralNominalRecursiveCandidates.privateState registry c (root i) display [(x,x)]) at present
  unfold GeneralNominalRecursiveCandidates.privateState at present
  rw [calculated snap] at present
  let k := source c.state.seed key
  have extra : k ∈ GeneralNominalState.sources c.state ∨
      k ∈ GeneralNominalAllocation.reserved c.state registry i := by
    simp only [GeneralNominalState.sources,GeneralNominalState.extend,GeneralNominalAllocation.propagate,
      List.append_nil,List.flatMap_append,List.mem_append,root] at present ⊢
    rcases present with (base | reserved) | ((old | more) | checks)
    · exact Or.inl (Or.inl (Or.inl base))
    · rcases reserved with prior | new
      · exact Or.inl (Or.inl (Or.inr prior))
      · exact .inr new
    · exact Or.inl (Or.inr old)
    · have names : display.inputNames = [0] := rfl
      simp [names,GeneralNominalAllocation.cross,GeneralNominalAllocation.merges,
        GeneralNominalAllocation.occurrences,bindings,captured,snap.original,GeneralNominalState.atomSources,
        GeneralNominalState.typeSources,ne] at more
    · simp [selfChecks,captured,snap.original,GeneralNominalState.atomSources,
        GeneralNominalState.typeSources,ne] at checks
  rcases extra with old | reserved
  · exact List.mem_append_left _ (snap.clean _ old)
  · obtain ⟨other,member,same⟩ := List.mem_map.mp reserved
    have id := (GeneralNominalIdentities.source_identity c.state.seed other key).mp same
    subst other
    exact List.mem_append_right _ member

private theorem refresh_snapshot {x : Fin s.context.state.base.slots} (snap : Snapshot s.context x) {after : Context}
    (certificate : Refresh s after) :
    Snapshot after (certificate.refines.base.embed x) := by
  let refinement := certificate.refines
  refine ⟨refinement.constructors.trans snap.catalog,
    certificate.interpretation.trans snap.interpretation,refinement.seed.trans snap.seed,
    (refinement.base.source x).trans snap.original,refinement.nominals x _ snap.recorded,?_⟩
  intro key found
  rw [refinement.seed] at found
  exact refinement.allocated key (snap.clean key (certificate.support _ found))

private theorem invariant {i : Nat} (path : Reachable registry context (root i) s) :
    Invariant s := by
  induction path with
  | refl =>
    refine ⟨⟨(0 : Fin 1),rfl,rfl,rfl,rfl,rfl,?_⟩,
      (initial_models ..).mpr state_models,?_,?_⟩
    · intro key present
      change source context.state.seed key ∈ GeneralNominalState.sources context.state at present
      have high := GeneralNominalIdentities.source_above_seed context.state.seed key
      have bound := GeneralNominalAllocation.member_le_max _ _ present
      have low : (GeneralNominalState.sources context.state).foldr max 0 ≤ context.state.seed := by
        decide +kernel
      exact (Nat.not_le_of_lt high (Nat.le_trans bound low)).elim
    · intro site found
      exact ⟨i,List.mem_singleton.mp found⟩
    · intro _ member; cases member
  | @tail before after path update ih =>
    obtain ⟨focus,generated,action⟩ := update
    obtain ⟨x,snap⟩ := ih.shape
    cases action with
    | enqueue _ _ absent =>
      obtain ⟨site,member,same⟩ := generated_recorded path generated
      exact (absent site member same).elim
    | refresh _ _ certificate _ _ _ _ =>
      exact ⟨⟨_,refresh_snapshot snap certificate⟩,(refresh_models certificate model).mpr ih.models,
        ih.sites,ih.packets⟩
    | merge first last one two _ _ =>
      obtain ⟨a,rfl⟩ := ih.sites _ one
      obtain ⟨b,rfl⟩ := ih.sites _ two
      refine ⟨⟨x,snap.catalog,snap.interpretation,snap.seed,snap.original,snap.recorded,?_⟩,
        (merge_models ..).mpr ⟨ih.models,PresenceNormalForm.all_nil _ _⟩,ih.sites,ih.packets⟩
      intro key present
      apply snap.clean key
      simpa only [merge,GeneralNominalDemandMerging.outputAtoms,pointSite,root,
        List.flatMap_nil,GeneralNominalState.sources,GeneralNominalState.extend,List.append_nil] using present
    | install packet emitted enabled _ =>
      obtain ⟨r,ctx,site,d,valid,bounds⟩ := packet
      obtain ⟨rfl,rfl,member,visible,_,found,_⟩ := enabled
      obtain ⟨invocation,rfl⟩ := ih.sites _ member
      have eq : d = display := List.mem_singleton.mp visible
      subst d
      have eq : bounds = [(x,x)] := Option.some.inj (found.symm.trans (located snap invocation))
      subst bounds
      refine ⟨⟨x,after_install snap invocation⟩,
        (install_models _ (entry before.context x invocation) emitted rfl model).mpr
          ⟨ih.models,holds snap ih.models.1 invocation⟩,?_,?_⟩
      · intro site present
        rcases List.mem_append.mp present with old | new
        · exact ih.sites _ old
        · rw [emitted.canonical] at new
          change site ∈ (entry before.context x invocation).children.map pointSite at new
          rw [children snap,List.map_cons,List.map_nil] at new
          exact ⟨_,List.mem_singleton.mp new⟩
      · intro p present
        rcases List.mem_cons.mp present with rfl | old
        · exact direct snap invocation
        · exact ih.packets _ old

/-- Stability would supply where accessibility. Yet the selected
declaration at every possible invocation demands its successor. -/
theorem no_halt {i : Nat} (path : Reachable registry context (root i) s)
    (halted : ∀ t, ¬ Step registry (root i) s t) : False := by
  have inv := invariant path
  obtain ⟨x,snap⟩ := inv.shape
  have final := Final.of_direct registry_checked path halted
    (fun a one b two _ => congrArg Declaration.id
      ((List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm)) inv.packets
  have impossible : ∀ q, Acc (CommonRoleOutermostResolver.Child
      (B4TargetV3.Local (GeneralNominalSaturationEvidence.boundary roles) registry s)) q →
      ∀ j, q = root j → False := by
    intro q accessible
    induction accessible with
    | intro q _ ih =>
      intro j same
      subst q
      have localRule := selected snap inv.models.1 j
      cases localRule with
      | selected safe unique =>
        exact ih (root (next j)) ⟨1,_,.selected safe unique,List.mem_singleton_self _⟩ (next j) rfl
  exact impossible _ (GeneralNominalSaturationEvidence.where_accessible final .root) i rfl

/-- Halting is the only missing field of Final in this example.
Every reachable journal has a model and satisfies both source conditions. -/
theorem every_stage {i : Nat} (path : Reachable registry context (root i) s) :
    Models s model ∧ Reflected s ∧ Coherent registry s.sites ∧ ∃ t, Step registry (root i) s t := by
  have inv := invariant path
  refine ⟨inv.models,reflected_of_direct path inv.packets,
    coherent_of_unique_role registry_checked path ?_,?_⟩
  · intro a one b two _
    exact congrArg Declaration.id ((List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm)
  · exact Classical.byContradiction fun none => no_halt path (not_exists.mp none)

/-- The actual update relation fails accessibility for every initial
occurrence identity. -/
theorem not_accessible (i : Nat) :
    ¬ Acc (fun t s => Step registry (root i) s t) (initial context (root i)) := by
  have impossible : ∀ s, Acc (fun t s => Step registry (root i) s t) s →
      Reachable registry context (root i) s → False := by
    intro s accessible
    induction accessible with
    | intro s _ ih =>
      intro path
      apply no_halt path
      intro t step
      exact ih t step (.tail path step)
  exact fun acc => impossible _ acc .refl

theorem checked_without_basis (i : Nat) :
    Checked registry ∧ Models (initial context (root i)) model ∧
    ¬ Nonempty (GeneralNominalSaturationProgress.FiniteBasis registry (root i) (initial context (root i))) :=
  ⟨registry_checked,(initial_models ..).mpr state_models,fun ⟨basis⟩ =>
    not_accessible i (GeneralNominalSaturationProgress.accessible_of_finite_basis basis)⟩

end Yulang.GeneralNominalSaturationCycle
