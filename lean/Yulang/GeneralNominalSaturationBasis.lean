import Yulang.GeneralNominalSaturationTable

/-!
# A finite progress basis for certified nominal inputs

Facts are enumerated from the initial table. Every actual update adds one
of them. Fresh output sources may become known on a later refresh, even
when a child itself has no visible implementation. The source universe
therefore includes every reserved name and every named output target.
-/
namespace Yulang.GeneralNominalSaturationBasis

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationTable
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (Site pointSite)
open GeneralNominalRecursiveCandidates (Context)
open GeneralNominalSaturationProgress (Fact Holds FiniteBasis)

variable {c : Context} {r : Registry} {checked : Checked r} {root : Occurrence r.roles}
  {table : Table c r.roles} {s : State r.roles}

def names (r : Registry) (table : Table c r.roles) : List Nat :=
  GeneralNominalState.sources c.state ++ table.flatMap fun e =>
    GeneralNominalAllocation.reserved c.state r e.request.identity ++
      e.request.demand.outputs.map GeneralSourceState.Output.target

def facts (checked : Checked r) (table : Table c r.roles) : List (Fact r.roles) :=
  ((names r table).map Fact.known) ++ table.flatMap fun e =>
    (r.declarations.attach.map fun d => Fact.constraints (template checked e d)) ++
    table.flatMap fun f =>
      [Fact.edge e.request f.request,Fact.alias e.request.identity f.request.identity]

private def Recorded (table : Table c roles) (site : Site roles) : Prop :=
  ∃ e ∈ table, site = pointSite e.request

private theorem output_name {site : Site r.roles} (known : Recorded table site)
    {output : GeneralSourceState.Output} (present : output ∈ site.occurrence.demand.outputs) :
    output.target ∈ names r table := by
  obtain ⟨e,member,rfl⟩ := known
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨e,member,List.mem_append_right _ (List.mem_map_of_mem present)⟩)

private theorem merge_bound {first last : Site r.roles}
    (left : Recorded table first) (right : Recorded table last)
    (source : Nat) (present : source ∈
      (GeneralNominalDemandMerging.outputAtoms first last).flatMap GeneralNominalState.atomSources) :
    source ∈ names r table := by
  obtain ⟨atom,inAtoms,atAtom⟩ := List.mem_flatMap.mp present
  obtain ⟨a,one,inner⟩ := List.mem_flatMap.mp inAtoms
  obtain ⟨b,two,member⟩ := List.mem_flatMap.mp inner
  split at member
  · simp only [GeneralNominalAllocation.equations,List.mem_cons,List.not_mem_nil,or_false] at member
    have l := output_name (r := r) left one
    have h := output_name (r := r) right two
    rcases member with rfl | rfl <;>
      simp [GeneralNominalState.atomSources,GeneralNominalState.typeSources] at atAtom <;>
      rcases atAtom with rfl | rfl <;> assumption
  · cases member

private theorem support (ok : Verified checked root table) (path : Reachable r c root s) :
    (∀ site ∈ s.sites, Recorded table site) ∧
      ∀ id ∈ GeneralNominalState.sources s.context.state, id ∈ names r table := by
  induction path with
  | refl =>
    obtain ⟨e,member,same⟩ := ok.initial
    refine ⟨?_,fun _ found => List.mem_append_left _ found⟩
    intro site found
    exact ⟨e,member,(List.mem_singleton.mp found).trans (congrArg pointSite same.symm)⟩
  | tail path update ih =>
    obtain ⟨focus,generated,action⟩ := update
    cases action with
    | enqueue _ _ absent =>
      obtain ⟨site,member,same⟩ := generated_recorded path generated
      exact (absent _ member same).elim
    | refresh _ _ certificate _ _ _ _ =>
      exact ⟨ih.1,fun id found => ih.2 id (certificate.support id found)⟩
    | merge first last one two _ _ =>
      refine ⟨ih.1,?_⟩
      intro id member
      simp only [merge,GeneralNominalState.extend,GeneralNominalState.sources,List.append_nil,
        List.flatMap_append,List.mem_append] at member
      rcases member with base | (old | extra)
      · exact ih.2 id (List.mem_append_left _ (by simpa only [List.mem_append] using base))
      · exact ih.2 id (List.mem_append_right _ old)
      · exact merge_bound (ih.1 _ one) (ih.1 _ two) id extra
    | install packet emitted enabled _ =>
      obtain ⟨e,member,same⟩ := ih.1 _ enabled.2.2.1
      obtain ⟨_,children,reserved⟩ := represented ok path enabled member same
      constructor
      · intro site present
        rcases List.mem_append.mp present with old | new
        · exact ih.1 _ old
        · rw [emitted.canonical] at new
          obtain ⟨q,found,rfl⟩ := List.mem_map.mp new
          obtain ⟨child,inTable,rfl,_⟩ := children q found
          exact ⟨child,inTable,rfl⟩
      · intro id present
        rcases reserved id present with old | new
        · exact ih.2 id old
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,member,List.mem_append_left _ new⟩)

private theorem pair_facts (checked : Checked r) {e f : Entry c r.roles}
    (one : e ∈ table) (two : f ∈ table) :
    Fact.edge e.request f.request ∈ facts checked table ∧
    Fact.alias e.request.identity f.request.identity ∈ facts checked table := by
  constructor <;>
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,one,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,two,by simp⟩)⟩)

/-- The initial finite set suffices for every schedule. Repeat installations
with the same packet at different snapshots cannot silently generate
unboundedly many facts about the same output expressions. -/
def basis (ok : Verified checked root table) : FiniteBasis r root (initial c root) where
  facts := facts checked table
  covers := by
    intro before after path update
    have recorded := support ok path
    obtain ⟨focus,generated,action⟩ := update
    cases action with
    | enqueue _ _ absent =>
      obtain ⟨site,member,same⟩ := generated_recorded path generated
      exact (absent _ member same).elim
    | refresh _ _ _ id member unknown known =>
      exact ⟨.known id,List.mem_append_left _ (List.mem_map_of_mem (recorded.2 id member)),unknown,known⟩
    | merge first last one two _ novel =>
      obtain ⟨e,member,rfl⟩ := recorded.1 _ one
      obtain ⟨f,present,rfl⟩ := recorded.1 _ two
      exact ⟨_,(pair_facts checked member present).2,novel,merged_inputs ..⟩
    | install packet emitted enabled novel =>
      obtain ⟨e,member,same⟩ := recorded.1 _ enabled.2.2.1
      obtain ⟨⟨d,equivalent⟩,children,_⟩ := represented ok path enabled member same
      have committed := installed_committed before packet emitted
      by_cases old : Holds before (.constraints (template checked e d))
      · apply Classical.byContradiction
        intro missing
        apply novel
        refine ⟨fun m valid => (equivalent m valid).mpr (old m valid),?_⟩
        intro q found
        have new := committed.2 q found
        obtain ⟨child,present,rfl,_⟩ := children q found
        rw [same] at new ⊢
        apply Classical.byContradiction
        intro absent
        exact missing ⟨_,(pair_facts checked member present).1,absent,new⟩
      · refine ⟨.constraints (template checked e d),?_,old,?_⟩
        · exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨e,member,List.mem_append_left _ (List.mem_map.mpr ⟨d,List.mem_attach ..,rfl⟩)⟩)
        · intro m valid
          have prior := ((install_models before packet emitted enabled.2.1 m).mp valid).1
          exact (equivalent m prior).mp (committed.1 m valid)

theorem accessible (accepted : check checked root table = true) :
    Acc (fun after before => Step r root before after) (initial c root) :=
  GeneralNominalSaturationProgress.accessible_of_finite_basis (basis (verified accepted))

/-- Consider all children producible under any scheduling of updates,
even mixing edges of distinct executions. -/
def Child (r : Registry) (c : Context) (root : Occurrence r.roles)
    (child parent : Occurrence r.roles) : Prop :=
  ∃ s, Reachable r c root s ∧ (parent,child) ∈ s.edges

theorem smaller (ok : Verified checked root table)
    {e : Entry c r.roles} (member : e ∈ table)
    (edge : Child r c root child e.request) :
    ∃ f ∈ table, f.request = child ∧ f.depth < e.depth := by
  obtain ⟨s,path,found⟩ := edge
  induction path with
  | refl => cases found
  | tail path update ih =>
    obtain ⟨_,_,action⟩ := update
    cases action with
    | enqueue _ _ _ => exact ih found
    | refresh _ _ _ _ _ _ _ => exact ih found
    | merge _ _ _ _ _ _ => exact ih found
    | install packet _ enabled _ =>
      rcases List.mem_append.mp found with old | new
      · exact ih old
      · obtain ⟨q,present,equal⟩ := List.mem_map.mp new
        have same : packet.site.occurrence = e.request := congrArg Prod.fst equal
        have target : q = child := congrArg Prod.snd equal
        subst q
        have point := (reachable_journal path).1 _ enabled.2.2.1
        rw [same] at point
        exact (represented ok path enabled member point).2.1 child present

theorem all_paths (accepted : check checked root table = true) : Acc (Child r c root) root := by
  have ok := verified accepted
  have descent : ∀ e ∈ table, Acc (Child r c root) e.request := by
    intro e
    induction e using (measure Entry.depth).wf.induction with
    | h e ih =>
      intro member
      apply Acc.intro
      intro child edge
      obtain ⟨f,found,rfl,less⟩ := smaller ok member edge
      exact ih f less found
  obtain ⟨e,member,same⟩ := ok.initial
  have proof := descent e member
  rw [same] at proof
  exact proof

end Yulang.GeneralNominalSaturationBasis
