import Yulang.GeneralNominalSaturationInvariants
import Yulang.GeneralDictionaryRecursiveEvidence

/-!
# What the final journal certifies

The frozen private intervals are retained by each transition, including
refresh. The extra projection and materialization checks live outside those
intervals. A second invariant recovers source instances and the observations
justifying every merge, in any one final model. Finally, the original request
and the checked declaration/clause names determine the role of a site ID.
-/
namespace Yulang.GeneralNominalSaturationJournal

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (Site SameInputs)
open GeneralNominalCommonBridge (Assignment)
open GeneralDictionaryRecursiveEvidence (Instance)

variable {roles : Roles.RoleDecls} {registry : Registry} {context : GeneralNominalCandidates.Context}
  {state : State roles} {root : Occurrence roles} {model : Assignment}

/-- Context projection loses no private interval atoms, even when the
additional observation checks have not yet been fed back. -/
theorem retained (path : Reachable registry context root state)
    (valid : GeneralNominalState.Models state.context.state model) :
    ∀ packet ∈ state.packets, GeneralNominalState.Models packet.privateContext.state model := by
  induction path with
  | refl => intro _ impossible; cases impossible
  | @tail before _ _ update ih =>
    obtain ⟨_,_,action⟩ := update
    cases action with
    | enqueue _ _ _ => exact ih valid
    | install packet emitted enabled _ =>
      have old := GeneralNominalRefinements.models
        (GeneralNominalRefinements.installed packet.registry packet.context packet.site.occurrence
          packet.declaration packet.bounds) model valid
      rw [enabled.2.1] at old
      intro prior member
      rcases List.mem_cons.mp member with rfl | member
      · exact valid
      · exact ih old prior member
    | merge first last _ _ _ _ =>
      exact ih ((GeneralNominalState.extend_models before.context.state []
        (GeneralNominalDemandMerging.outputAtoms first last) model).mp valid).1
    | refresh _ _ certificate _ _ _ _ =>
      exact ih (GeneralNominalRefinements.models certificate.refines model valid)

/-- The residual obligations are only about observations in the *old*
reports and requests. No test about any new candidate occurs here. -/
def Reflected (state : State roles) : Prop :=
  ∀ packet ∈ state.packets, ∀ model, GeneralNominalState.Models state.context.state model →
    let report := GeneralNominalRecursiveCandidates.report packet.context packet.declaration packet.bounds
    GeneralNominalRecursiveInspection.ProjectionModels packet.context.state report model ∧
    GeneralNominalMaterialization.Models packet.context.state packet.declaration
      (GeneralNominalAllocation.capture packet.context.state packet.registry packet.site.occurrence.identity
        packet.declaration.id packet.bindings)
      report (GeneralNominalRecursiveCandidates.generated packet.registry packet.context
        packet.site.occurrence packet.declaration packet.checked packet.bounds) model

theorem complete_iff (path : Reachable registry context root state) :
    ContextComplete state ↔ Reflected state := by
  constructor
  · intro complete packet member model valid
    exact ((complete model valid).2.1 packet member).2
  · intro reflected model valid
    refine ⟨valid,fun packet member =>
      ⟨retained path valid packet member,reflected packet member model valid⟩,?_⟩
    intro site member
    rw [(reachable_journal path).1 site member]
    exact point_holds _ _

private theorem installed_instance {before : State roles} {packet : Packet roles}
    (enabled : Installable registry before packet) (holds : packet.Holds model) :
    Instance registry packet.context model packet.site.occurrence packet.declaration.id packet.children := by
  obtain ⟨rfl,_,_,visible,role,located,prepared,_⟩ := enabled
  obtain ⟨metadata,_,_,other,found,finished,ready,_⟩ := prepared
  have same := Option.some.inj (located.symm.trans found)
  subst other
  exact ⟨_,visible,packet.checked,rfl,role,_,located,finished,ready,rfl,metadata,holds⟩

/-- The context of each historical instance is exactly the one at which
the source was inspected. All instances share the supplied final model. -/
theorem recorded_instances (path : Reachable registry context root state)
    (valid : Models state model) :
    ∀ packet ∈ state.packets, packet.site ∈ state.sites ∧
      Instance registry packet.context model packet.site.occurrence packet.declaration.id packet.children := by
  induction path with
  | refl => intro _ impossible; cases impossible
  | tail _ update ih =>
    obtain ⟨_,_,action⟩ := update
    have growth := at_extends action
    have old := ih (growth.models model valid)
    have prior := fun packet member => And.intro (growth.sites _ (old packet member).1) (old packet member).2
    cases action with
    | enqueue _ _ _ => exact prior
    | merge _ _ _ _ _ _ => exact prior
    | refresh _ _ _ _ _ _ _ => exact prior
    | install packet _ enabled _ =>
      intro other member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨growth.sites _ enabled.2.2.1,installed_instance enabled (valid.2.1 _ (.head _))⟩
      · exact prior other member

private theorem specialize_inputs {first last : Site roles} {models : Assignment → Prop}
    (same : SameInputs models first last) (valid : models model) :
    SameInputs (· = model) first last := by
  refine ⟨same.1,?_⟩
  have related := same.2
  generalize first.inputs = xs at related ⊢
  generalize last.inputs = ys at related ⊢
  induction related with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨a,b,one,two,equal⟩ := head
    refine .cons ⟨a,b,one,two,?_⟩ ih
    rintro _ rfl
    exact equal _ valid

/-- Every actual merge was valid in this particular final model. This
retains observations even for a long chain of intervening refinements. -/
theorem recorded_merges (path : Reachable registry context root state)
    (valid : Models state model) :
    ∀ pair ∈ state.aliases, ∃ first ∈ state.sites, ∃ last ∈ state.sites,
      pair = (first.occurrence.identity,last.occurrence.identity) ∧ SameInputs (· = model) first last := by
  induction path with
  | refl => intro _ impossible; cases impossible
  | @tail before after _ update ih =>
    obtain ⟨_,_,action⟩ := update
    have growth := at_extends action
    have earlier := growth.models model valid
    have old : ∀ pair ∈ before.aliases, ∃ first ∈ after.sites, ∃ last ∈ after.sites,
        pair = (first.occurrence.identity,last.occurrence.identity) ∧ SameInputs (· = model) first last := by
      intro pair member
      obtain ⟨first,one,last,two,rest⟩ := ih earlier pair member
      exact ⟨first,growth.sites _ one,last,growth.sites _ two,rest⟩
    cases action with
    | enqueue _ _ _ => exact old
    | install _ _ _ _ => exact old
    | refresh _ _ _ _ _ _ _ => exact old
    | merge first last one two same _ =>
      intro pair member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨first,one,last,two,rfl,specialize_inputs same earlier⟩
      · exact old pair member

open GeneralNominalIdentities (source source_identity source_above_invocation)

/-- Only the original source ID can lie at or below the root. At higher
IDs we can recover the declaring implementation and the precise clause. -/
private def Origin (registry : Registry) (seed : Nat) (root site : Occurrence roles) : Prop :=
  site = root ∨ root.identity < site.identity ∧
    ∃ parent, ∃ decl ∈ registry.declarations, ∃ clause ∈ decl.requirements,
      site.identity = source seed (parent,decl.id,6,clause.id,0) ∧ site.demand.role = clause.role

private theorem child_clause {packet : Packet roles} {child : Occurrence roles}
    (member : child ∈ packet.children) :
    ∃ clause ∈ packet.declaration.requirements,
      child.identity = source packet.context.state.seed
        (packet.site.occurrence.identity,packet.declaration.id,6,clause.id,0) ∧
      child.demand.role = clause.role := by
  obtain ⟨emission,canonical,rfl⟩ := List.mem_map.mp member
  have original := (GeneralCanonicalChildOrder.canonicalEmit_perm _ _ packet.checked _ _).mem_iff.mpr canonical
  obtain ⟨clause,_,rfl⟩ := List.mem_map.mp original
  exact ⟨clause.val,clause.property,rfl,rfl⟩

theorem child_later {packet : Packet roles} {child : Occurrence roles}
    (member : child ∈ packet.children) : packet.site.occurrence.identity < child.identity := by
  obtain ⟨clause,_,key,_⟩ := child_clause member
  rw [key]
  exact source_above_invocation packet.context.state.seed
    (packet.site.occurrence.identity,packet.declaration.id,6,clause.id,0)

private theorem child_origin {packet : Packet roles} {seed : Nat} {child : Occurrence roles}
    (visible : packet.declaration ∈ registry.declarations)
    (fixed : packet.context.state.seed = seed)
    (parent : Origin registry seed root packet.site.occurrence)
    (member : child ∈ packet.children) : Origin registry seed root child := by
  have lower : root.identity ≤ packet.site.occurrence.identity := by
    rcases parent with same | later
    · exact Nat.le_of_eq (congrArg Occurrence.identity same.symm)
    · exact Nat.le_of_lt later.1
  obtain ⟨clause,found,key,role⟩ := child_clause member
  rw [fixed] at key
  exact .inr ⟨Nat.lt_of_le_of_lt lower (child_later member),packet.site.occurrence.identity,
    packet.declaration,visible,clause,found,key,role⟩

private theorem origins (path : Reachable registry context root state) :
    state.context.state.seed = context.state.seed ∧
    ∀ site ∈ state.sites, Origin registry context.state.seed root site.occurrence := by
  induction path with
  | refl =>
    refine ⟨rfl,?_⟩
    intro site member
    have same := List.mem_singleton.mp member
    subst site
    exact .inl rfl
  | tail path update ih =>
    obtain ⟨_,generated,action⟩ := update
    cases action with
    | enqueue focus _ _ =>
      obtain ⟨site,member,equal⟩ := generated_recorded path generated
      refine ⟨ih.1,?_⟩
      intro other found
      rcases List.mem_append.mp found with old | new
      · exact ih.2 other old
      · have same := List.mem_singleton.mp new
        subst other
        rw [← equal]
        exact ih.2 site member
    | merge _ _ _ _ _ _ => exact ih
    | refresh _ _ certificate _ _ _ _ => exact ⟨certificate.refines.seed.trans ih.1,ih.2⟩
    | install packet emitted enabled _ =>
      have seed := (congrArg (fun c : GeneralNominalCandidates.Context => c.state.seed)
        enabled.2.1).trans ih.1
      refine ⟨seed,?_⟩
      intro site member
      rcases List.mem_append.mp member with old | new
      · exact ih.2 site old
      · apply child_origin enabled.2.2.2.1 seed (ih.2 _ enabled.2.2.1)
        rw [← emitted.exact]
        exact List.mem_map_of_mem new

private theorem same_clause {decl : Declaration} {a b : Clause}
    (unique : (decl.requirements.map Clause.id).Nodup)
    (one : a ∈ decl.requirements) (two : b ∈ decl.requirements) (same : a.id = b.id) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp one
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp two
  have equal : i = j := by
    apply (unique.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp
    simpa only [List.getElem_map] using same
  subst j
  rfl

/-- Even if there are repeated visits and different captures, the allocator
cannot assign one ID to requests of two different roles. -/
theorem same_role (checked : Checked registry) (path : Reachable registry context root state)
    {first last : Site roles} (one : first ∈ state.sites) (two : last ∈ state.sites)
    (equal : first.occurrence.identity = last.occurrence.identity) :
    first.occurrence.demand.role = last.occurrence.demand.role := by
  have sites := (origins path).2
  rcases sites first one with same | ⟨later,parent,d,visible,c,member,key,role⟩
  · rw [same] at equal ⊢
    rcases sites last two with other | later
    · rw [other]
    · exact (Nat.ne_of_lt later.1 equal).elim
  · rcases sites last two with other | ⟨_,parent',e,present,k,found,key',role'⟩
    · rw [other] at equal
      exact (Nat.ne_of_lt later equal.symm).elim
    · rw [key,key'] at equal
      have encoded := (source_identity _ _ _).mp equal
      have ids : d.id = e.id := congrArg (fun p => p.2.1) encoded
      have clauses : c.id = k.id := congrArg (fun p => p.2.2.2.1) encoded
      have same := GeneralDictionaryEmissionPlans.declaration_key_unique registry checked d e visible present ids
      subst e
      have same := same_clause (checked.2 d visible).identified.1 member found clauses
      subst k
      exact role.trans role'.symm

/-- A purely syntactic sufficient test for reflection. A projected value
comes from an actual slot in a recorded nominal descriptor. -/
def Argument (state : GeneralNominalState.State) (ref : GeneralNominalRecursiveInspection.Origin)
    (bounds : GeneralNominalInspection.Bounds state) : Prop :=
  ∃ slot descriptor index, state.nominals slot = some descriptor ∧
    descriptor.arguments[index]? = some (.type bounds) ∧
    ref = .nominal (.source (state.base.source slot)) descriptor.declaration.name index

/-- Allows arbitrary where lists with simple variable requests, captures
with unknown provenance and direct nominal arguments. Repeated actual
captures must refer to the same argument. Compound requests and deeper
projections may instead be handled by proving Reflected directly. -/
def Direct (packet : Packet roles) : Prop :=
  let report := GeneralNominalRecursiveCandidates.report packet.context packet.declaration packet.bounds
  GeneralNominalRecursiveCandidates.generated packet.registry packet.context packet.site.occurrence
      packet.declaration packet.checked packet.bounds = {} ∧
  report.tests = [] ∧
  (∀ anchor ∈ report.anchors, Argument packet.context.state anchor.1 anchor.2) ∧
  ∀ first ∈ report.captures, ∀ last ∈ report.captures, first.name = last.name →
    ∀ ref, first.origin = some ref → Argument packet.context.state ref last.bounds ∧
      ∀ other, last.origin = some other → ref = other

theorem reflected_of_direct (path : Reachable registry context root state)
    (direct : ∀ packet ∈ state.packets, Direct packet) : Reflected state := by
  intro packet member model valid
  have old := GeneralNominalRefinements.models
    (GeneralNominalRefinements.installed packet.registry packet.context packet.site.occurrence
      packet.declaration packet.bounds) model (retained path valid packet member)
  obtain ⟨empty,tests,anchors,captures⟩ := direct packet member
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro anchor present
    obtain ⟨slot,descriptor,index,recorded,found,same⟩ := anchors anchor present
    rw [same]
    exact GeneralNominalRecursiveInspection.nominal_argument_bounds _ _ old slot descriptor recorded
      index _ found
  · intro test present
    rw [tests] at present
    cases present
  · intro first one last two name ref origin
    obtain ⟨slot,descriptor,index,recorded,found,rfl⟩ := (captures first one last two name ref origin).1
    exact (GeneralNominalRecursiveInspection.nominal_argument_bounds _ _ old slot descriptor recorded
      index _ found).2
  · intro first one last two name ref other origin another x y left right
    obtain ⟨⟨slot,descriptor,index,_,_,same⟩,equal⟩ := captures first one last two name ref origin
    have both := equal other another
    subst other
    subst ref
    exact GeneralNominalRecursiveInspection.nominal_observation_unique model
      (.argument (.source (packet.context.state.base.source slot)) descriptor.declaration.name index)
      x y left right
  · rw [empty]
    exact GeneralNominalMaterialization.empty_models _ _ _ _ _

end Yulang.GeneralNominalSaturationJournal
