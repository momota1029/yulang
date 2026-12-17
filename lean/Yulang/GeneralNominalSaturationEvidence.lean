import Yulang.GeneralNominalSaturationJournal
import Yulang.GeneralDictionaryRecursiveEvidenceReadback

/-!
# Source evidence at a fixed point of nominal propagation

The two declarative obligations are separate. Reflected concerns observations
in old source equations. Coherent concerns keys of source instances on equal
inputs in a single model, across contexts. Neither mentions the choice of the
next installable candidate. One visible implementation per role suffices for
the latter condition, with no extra hypothesis on site numbering.

The finite dictionary comes from V3 classification. The actual successor
relation supplies the consistency and child reachability needed at *each*
selected node. A selected root yields a model and a single reconstructed
source tree valid in every final model. Where termination is conditional on
the fixed point and source conditions. Typing implementation bodies and
deriving a finite saturation basis from Checked are separate questions.
-/
namespace Yulang.GeneralNominalSaturationEvidence

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationJournal
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (Site SameInputs pointSite)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalLocalBoundary (Local recursiveFields)
open GeneralDictionaryRecursiveEvidence (Instance Evidence)
open CommonRoleOutermostResolver (All₂ Dictionary)

variable {roles : Roles.RoleDecls} {registry : Registry} {context : GeneralNominalCandidates.Context}
  {state : State roles} {root focus : Occurrence roles} {model : Assignment}
  {key : Nat} {children : List (Occurrence roles)}

/-- Equate IDs by actual input observations, whether or not there was
an operational merge. Non-point observations are not guessed. -/
inductive SameDemand (sites : List (Site roles)) (model : Assignment) : Nat → Nat → Prop where
  | refl (i) : SameDemand sites model i i
  | inputs {first last} : first ∈ sites → last ∈ sites → SameInputs (· = model) first last →
      SameDemand sites model first.occurrence.identity last.occurrence.identity
  | symm : SameDemand sites model i j → SameDemand sites model j i
  | trans : SameDemand sites model i j → SameDemand sites model j k → SameDemand sites model i k

/-- Source-level non-overlap. Different contexts may describe the same
inputs, and the child lists need not be identical. -/
def Coherent (registry : Registry) (sites : List (Site roles)) : Prop :=
  ∀ model, ∀ first ∈ sites, ∀ last ∈ sites,
    SameDemand sites model first.occurrence.identity last.occurrence.identity →
    ∀ a b i j xs ys, Instance registry a model first.occurrence i xs →
      Instance registry b model last.occurrence j ys → i = j

theorem same_demand_of_alias (path : Reachable registry context root state)
    (valid : Models state model) (equal : Alias state left right) :
    SameDemand state.sites model left right := by
  induction equal with
  | refl => exact .refl _
  | edge member =>
    obtain ⟨first,one,last,two,pair,same⟩ := recorded_merges path valid _ member
    cases pair
    exact .inputs one two same
  | symm _ ih => exact .symm ih
  | trans _ _ one two => exact .trans one two

theorem coherent_of_unique_role (checked : Checked registry) (path : Reachable registry context root state)
    (unique : ∀ a ∈ registry.declarations, ∀ b ∈ registry.declarations, a.role = b.role → a.id = b.id) :
    Coherent registry state.sites := by
  intro model first one last two same a b i j xs ys left right
  let names := fun id role => ∃ site ∈ state.sites,
    site.occurrence.identity = id ∧ site.occurrence.demand.role = role
  have respects : ∀ {i j}, SameDemand state.sites model i j →
      ∀ role, names i role ↔ names j role := by
    intro i j equal
    induction equal with
    | refl => exact fun _ => Iff.rfl
    | symm _ ih => exact fun role => (ih role).symm
    | trans _ _ ih₁ ih₂ => exact fun role => (ih₁ role).trans (ih₂ role)
    | @inputs x y xmem ymem inputs =>
      intro role
      constructor
      · rintro ⟨site,member,eq,found⟩
        exact ⟨y,ymem,rfl,inputs.1.symm.trans ((same_role checked path member xmem eq).symm.trans found)⟩
      · rintro ⟨site,member,eq,found⟩
        exact ⟨x,xmem,rfl,inputs.1.trans ((same_role checked path member ymem eq).symm.trans found)⟩
  obtain ⟨site,member,eq,role⟩ := (respects same first.occurrence.demand.role).mp ⟨first,one,rfl,rfl⟩
  obtain ⟨d,visible,_,rfl,head,_⟩ := left
  obtain ⟨e,present,_,rfl,other,_⟩ := right
  exact unique d visible e present (head.trans
    (role.symm.trans ((same_role checked path member two eq).trans other.symm)))

/-- Use the branch witness *only* to check compatibility with past
instances. Stability, not this witness, will give arbitrary-model evidence. -/
theorem selected_installable (path : Reachable registry context root state)
    (stable : Stable registry state root) (reflected : Reflected state)
    (coherent : Coherent registry state.sites) (generated : Generated state root focus)
    (selected : Local (recursiveFields roles) registry state.context focus (.selected key children)) :
    ∃ packet : Packet roles, Installable registry state packet ∧
      packet.site.occurrence = focus ∧ packet.declaration.id = key ∧ packet.children = children := by
  have survivor : GeneralNominalRecursiveCandidates.Survivor registry state.context focus key children := by
    cases selected with | selected _ unique => exact unique.1
  obtain ⟨site,member,same⟩ := generated_recorded path generated
  rw [(reachable_journal path).1 site member,same] at member
  obtain ⟨_,decl,visible,valid,identity,role,bounds,located,prepared,emitted⟩ := survivor
  let packet : Packet roles := ⟨registry,state.context,pointSite focus,decl,valid,bounds⟩
  have exactChildren : packet.children = children := emitted.symm
  obtain ⟨other,found,finished,defined,model,branch⟩ := prepared.2.2.2
  have equal := Option.some.inj (located.symm.trans found)
  subst other
  have full := (complete_iff path).mpr reflected model
    (GeneralNominalRecursiveCandidates.branch_interval_sound _ _ _ _ _ _ _ branch).1
  refine ⟨packet,?_,rfl,identity,exactChildren⟩
  refine ⟨rfl,rfl,member,visible,role,located,prepared,?_,?_,?_,model,full,branch⟩
  · change Local (recursiveFields roles) registry state.context focus (.selected decl.id packet.children)
    rw [identity,exactChildren]
    exact selected
  · intro prior present alias
    obtain ⟨recorded,instanceRule⟩ := recorded_instances path full prior present
    exact coherent model _ member _ recorded (same_demand_of_alias path full alias)
      state.context prior.context decl.id prior.declaration.id children prior.children
      ⟨decl,visible,valid,rfl,role,bounds,located,finished,defined,emitted,prepared.1,branch⟩ instanceRule
  · exact (stable focus generated).2.2.1 _ member rfl

/-- Frozen context selection now implies actual child edges and a semantic
instance for the very same declaration in each final model. -/
theorem selected_step (checked : Checked registry) (path : Reachable registry context root state)
    (stable : Stable registry state root) (reflected : Reflected state)
    (coherent : Coherent registry state.sites) (generated : Generated state root focus)
    (selected : Local (recursiveFields roles) registry state.context focus (.selected key children)) :
    (∃ model, Models state model) ∧
    (∀ child ∈ children, Generated state root child ∧ focus.identity < child.identity) ∧
    ∀ model, Models state model → Instance registry state.context model focus key children := by
  obtain ⟨packet,enabled,rfl,rfl,rfl⟩ := selected_installable path stable reflected coherent generated selected
  have committed := (stable _ generated).2.1 packet rfl enabled
  obtain ⟨rfl,contextEq,_,visible,_,located,_,_,_,_,witness,consistent,_⟩ := enabled
  refine ⟨⟨witness,consistent⟩,fun child member =>
    ⟨.child generated (committed.2 child member),child_later member⟩,?_⟩
  intro model valid
  have survivor : GeneralNominalRecursiveCandidates.Survivor packet.registry state.context
      packet.site.occurrence packet.declaration.id packet.children := by
    cases selected with | selected _ unique => exact unique.1
  rw [← contextEq] at survivor ⊢
  exact GeneralDictionaryRecursiveEvidence.survivor_instance_of_branch _ checked _ _ _ _ _ survivor
    packet.declaration visible packet.checked rfl packet.bounds located (committed.1 model valid)

/-- The source boundary uses the journal for updates and model membership,
the frozen context for classification and indexed source evidence. -/
def remaining (roles : Roles.RoleDecls) :
    GeneralNominalLocalBoundary.Remaining (GeneralNominalSaturationBoundary.vocabulary roles) where
  Step := Step
  Stable := Stable
  Generated := fun _ => Generated
  Evidence := fun r s => Evidence r s.context

def boundary (roles : Roles.RoleDecls) :=
  GeneralNominalLocalBoundary.complete (GeneralNominalSaturationBoundary.localFields roles) (remaining roles)

/-- A finite execution from the initial context, with no further enabled
update. Reflection and source non-overlap are explicit, separate conditions. -/
structure Final (registry : Registry) (context : GeneralNominalCandidates.Context)
    (root : Occurrence roles) (state : State roles) : Prop where
  checked : Checked registry
  path : Reachable registry context root state
  halted : ∀ after, ¬ Step registry root state after
  reflected : Reflected state
  coherent : Coherent registry state.sites

/-- A sufficient fragment with only list, declaration and descriptor tests
on the returned journal. No semantic coherence or projection proof is
required as an additional input. -/
theorem Final.of_direct (checked : Checked registry) (path : Reachable registry context root state)
    (halted : ∀ after, ¬ Step registry root state after)
    (unique : ∀ a ∈ registry.declarations, ∀ b ∈ registry.declarations, a.role = b.role → a.id = b.id)
    (direct : ∀ packet ∈ state.packets, Direct packet) :
    Final registry context root state :=
  ⟨checked,path,halted,reflected_of_direct path direct,coherent_of_unique_role checked path unique⟩

/-- A where descent cannot leave the site's finite ID range at a fixed
point. This uses no Paterson measure on arbitrary regular snapshots. -/
theorem where_accessible (final : Final registry context root state)
    (generated : Generated state root focus) :
    Acc (CommonRoleOutermostResolver.Child (B4TargetV3.Local (boundary roles) registry state)) focus := by
  let ids := state.sites.map fun site => site.occurrence.identity
  let rank := fun q : Occurrence roles => ids.foldr max 0 - q.identity
  induction focus using (measure rank).wf.induction with
  | h parent ih =>
    apply Acc.intro
    rintro child ⟨key,cs,selected,member⟩
    have localRule : Local (recursiveFields roles) registry state.context parent (.selected key cs) := by
      cases selected with | selected safe unique => exact .selected safe unique
    obtain ⟨next,later⟩ := (selected_step final.checked final.path (halted_stable final.halted)
      final.reflected final.coherent generated localRule).2.1 child member
    obtain ⟨site,present,equal⟩ := generated_recorded final.path next
    have upper := GeneralNominalAllocation.member_le_max ids child.identity
      (List.mem_map.mpr ⟨site,present,congrArg Occurrence.identity equal⟩)
    apply ih child _ next
    change ids.foldr max 0 - child.identity < ids.foldr max 0 - parent.identity
    omega

private theorem selected_node {v : B4Target.Vocabulary} {b : B4Target.SourceBoundary v}
    {r : v.Registry} {s : v.State} {q : v.Demand} {ds : List Dictionary}
    (derived : B4TargetV3.Classify b r s q (.selected (.node key ds))) :
    ∃ cs, B4TargetV3.Local b r s q (.selected key cs) ∧
      All₂ (fun c d => B4TargetV3.Classify b r s c (.selected d)) cs ds := by
  cases derived with
  | selected safe unique all => exact ⟨_,.selected safe unique,all⟩

mutual
  theorem dictionary_evidence {focus : Occurrence roles} (final : Final registry context root state)
      (generated : Generated state root focus) (dictionary : Dictionary)
      (derived : B4TargetV3.Classify (boundary roles) registry state focus (.selected dictionary))
      (valid : Models state model) : Evidence registry state.context model focus dictionary := by
    cases dictionary with
    | node key dictionaries =>
      obtain ⟨_,localRule,all⟩ := selected_node derived
      cases localRule with
      | selected safe unique =>
        obtain ⟨_,next,instances⟩ := selected_step final.checked final.path (halted_stable final.halted)
          final.reflected final.coherent generated (.selected safe unique)
        exact GeneralDictionaryRecursiveEvidence.evidence_node _ _ _ _ _ _ _ (instances model valid)
          (dictionaries_evidence final _ _ (fun child member => (next child member).1) all valid)
  termination_by sizeOf dictionary

  theorem dictionaries_evidence (final : Final registry context root state)
      (demands : List (Occurrence roles)) (dictionaries : List Dictionary)
      (generated : ∀ child ∈ demands, Generated state root child)
      (derived : All₂ (fun q d => B4TargetV3.Classify (boundary roles) registry state q (.selected d))
        demands dictionaries) (valid : Models state model) :
      All₂ (Evidence registry state.context model) demands dictionaries := by
    cases derived with
    | nil => exact .nil
    | cons head rest =>
      exact .cons (dictionary_evidence final (generated _ (.head _)) _ head valid)
        (dictionaries_evidence final _ _ (fun q mem => generated q (.tail _ mem)) rest valid)
  termination_by sizeOf dictionaries
end

/-- One actual reconstruction, including child order and multiplicities.
Nonemptiness of the set of final models follows from selection itself. -/
theorem fixed_readback {state : State registry.roles} {root focus : Occurrence registry.roles}
    (final : Final registry context root state)
    (generated : Generated state root focus) (dictionary : Dictionary)
    (derived : B4TargetV3.Classify (boundary registry.roles) registry state focus (.selected dictionary)) :
    (∃ model, Models state model) ∧
    ∃ tree, GeneralDictionaryRecursiveReadback.reconstruct registry final.checked state.context
        dictionary focus = some tree ∧
      GeneralSourceDictionaries.Readback focus dictionary tree ∧
      ∀ model, Models state model →
        GeneralSourceDictionaries.Evidence (Instance registry state.context model) tree := by
  have consistent : ∃ model, Models state model := by
    cases dictionary with
    | node _ _ =>
      obtain ⟨_,localRule,_⟩ := selected_node derived
      cases localRule with
      | selected safe unique => exact (selected_step final.checked final.path (halted_stable final.halted)
        final.reflected final.coherent generated (.selected safe unique)).1
  refine ⟨consistent,?_⟩
  obtain ⟨model,valid⟩ := consistent
  obtain ⟨tree,read,exactTree,_,all⟩ := GeneralDictionaryRecursiveEvidence.evidence_fixed_readback
    registry final.checked _ model focus dictionary (dictionary_evidence final generated _ derived valid)
  exact ⟨tree,read,exactTree,fun m models => all m (dictionary_evidence final generated _ derived models)⟩

open CommonRoleOutermostResolver (Protocol FrontierExact Tree Resolves resolve)

private theorem unique_children {state : State registry.roles} {root : Occurrence registry.roles}
    (final : Final registry context root state) (q : Occurrence registry.roles) :
    GeneralNominalLocalBoundary.SurvivorChildrenFunctional
      (GeneralNominalSaturationBoundary.localFields registry.roles) registry state q :=
  GeneralNominalLocalBoundary.recursive_survivor_functional registry.roles registry
    ⟨rfl,final.checked⟩ state.context q

/-- Choose from total, functional local judgments. This is a mathematical
protocol and does not assert a decision procedure for model existence. -/
noncomputable def protocol {state : State registry.roles} {root : Occurrence registry.roles}
    (final : Final registry context root state) : Protocol (Occurrence registry.roles) where
  frontier := fun q => Classical.choose (GeneralNominalLocalBoundary.local_total (unique_children final q))
  Local := B4TargetV3.Local (boundary registry.roles) registry state

theorem frontier_exact {state : State registry.roles} {root : Occurrence registry.roles}
    (final : Final registry context root state) : FrontierExact (protocol final) := by
  intro q f
  have chosen := Classical.choose_spec (GeneralNominalLocalBoundary.local_total (unique_children final q))
  have transfer := GeneralNominalLocalBoundary.local_extension
    (b := GeneralNominalSaturationBoundary.localFields registry.roles)
    (r := registry) (s := state) (d := q) (remaining registry.roles) f
  constructor
  · intro equal
    subst f
    exact transfer.mp chosen
  · intro rule
    exact GeneralNominalLocalBoundary.local_functional chosen (transfer.mpr rule)

/-- The existing outer resolver runs on every generated request, even
when its diagnostic tree has no completed projection. -/
noncomputable def run {state : State registry.roles} {root focus : Occurrence registry.roles}
    (final : Final registry context root state) (generated : Generated state root focus) : Tree :=
  resolve (protocol final) (frontier_exact final) focus (where_accessible final generated)

theorem run_exact {state : State registry.roles} {root focus : Occurrence registry.roles}
    (final : Final registry context root state) (generated : Generated state root focus) (tree : Tree) :
    run final generated = tree ↔
      Resolves (B4TargetV3.Local (boundary registry.roles) registry state) focus tree :=
  CommonRoleOutermostResolver.resolve_tree_exact_of_frontier_exact _ (frontier_exact final)
    focus (where_accessible final generated) tree

theorem run_readback {state : State registry.roles} {root focus : Occurrence registry.roles}
    (final : Final registry context root state) (generated : Generated state root focus)
    (dictionary : Dictionary)
    (done : B4TargetV3.Completed (run final generated) (.selected dictionary)) :
    (∃ model, Models state model) ∧
    ∃ tree, GeneralDictionaryRecursiveReadback.reconstruct registry final.checked state.context
        dictionary focus = some tree ∧
      GeneralSourceDictionaries.Readback focus dictionary tree ∧
      ∀ model, Models state model →
        GeneralSourceDictionaries.Evidence (Instance registry state.context model) tree :=
  fixed_readback final generated dictionary
    (B4TargetV3.tree_classifies _ _ _ _ _ _ ((run_exact final generated _).mp rfl) done)

/-- Separate the progress assumption from the two source conditions. No
strategy or closure certificate is an input to the terminating path. -/
theorem exists_final (checked : Checked registry)
    (basis : GeneralNominalSaturationProgress.FiniteBasis registry root (initial context root))
    (conditions : ∀ s, Reachable registry context root s → (∀ t, ¬ Step registry root s t) →
      Reflected s ∧ Coherent registry s.sites) :
    ∃ s, Final registry context root s := by
  have terminate : ∀ s, Acc (fun t s => Step registry root s t) s →
      Reachable registry context root s → ∃ t, Final registry context root t := by
    intro s accessible
    induction accessible with
    | intro s _ ih =>
      intro path
      by_cases next : ∃ t, Step registry root s t
      · obtain ⟨t,update⟩ := next
        exact ih t update (.tail path update)
      · have halted := not_exists.mp next
        obtain ⟨reflected,coherent⟩ := conditions s path halted
        exact ⟨s,checked,path,halted,reflected,coherent⟩
  exact terminate _ (GeneralNominalSaturationProgress.accessible_of_finite_basis basis) .refl

end Yulang.GeneralNominalSaturationEvidence
