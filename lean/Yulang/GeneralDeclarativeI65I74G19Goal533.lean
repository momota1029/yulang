import Yulang.GeneralDeclarativeI65I74G19OriginalClass533
import Yulang.GeneralDeclarativeI65I74G19Decision533

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedAmbiguity522
open GeneralDeclarativeI65.I72.CandidateTape485 (PreElection485 visible485)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceLedger502 SourceSupply522)
open GeneralDeclarativeI65.I72.OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open GeneralDeclarativeI65.I72.MergedOutput439 (printRequest)
open GeneralNominalCommonBridge (Assignment)

structure CaptureWire533 where
  lower : Nat
  center : Nat
  upper : Nat
  deriving DecidableEq, Repr

structure RequestWire533 where
  occurrence : List Nat
  role : Nat
  inputs : List CaptureWire533
  outputs : List (Nat × Nat)
  deriving DecidableEq, Repr

structure RowWire533 where
  occurrence : List Nat
  clause : Nat
  output : Nat
  name : Nat
  target : Nat
  deriving DecidableEq, Repr

def wireOfRequest533 (q : Request) : RequestWire533 :=
  ⟨q.occurrence,q.demand.role,q.demand.arguments.map (fun a => ⟨a.lower,a.center,a.upper⟩),
    q.demand.outputs.map (fun a => (a.name,a.target))⟩

structure ClassReport533 where
  parent : List Nat
  representative : Nat
  members : List (Nat × RequestWire533)
  obligations : List RowWire533
  result : Verdict533
  deriving DecidableEq, Repr

def wireOfRow533 (r : SiteRow) : RowWire533 :=
  ⟨r.occurrence,r.clauseOrdinal,r.outputOrdinal,r.name,r.target⟩

def rawClass533 {s q} (c : OriginalClass533 s q) : Bool :=
  checkRawDemandCycle496 s.base.core.current.ordinary q.demand ||
    checkRawDemandCycle496 s.base.core.current.ordinary c.headProblem.root.demand

def ClassConflict533 {s q} (c : OriginalClass533 s q) : Prop :=
  ¬ ∃ m : Model, FitsFull s m ∧ ExactClass m.assignment c.rows

theorem class_raw_means_parent_or_actual_representative_root_cycle533
    {s q} (c : OriginalClass533 s q) :
    rawClass533 c = true ↔ RootCycle s.base q ∨ RootCycle s.base c.headProblem.root := by
  have parent : checkRawDemandCycle496 s.base.core.current.ordinary q.demand = true ↔
      RootCycle s.base q := check_raw_demand_cycle_exact496 ..
  have child : checkRawDemandCycle496 s.base.core.current.ordinary c.headProblem.root.demand = true ↔
      RootCycle s.base c.headProblem.root := check_raw_demand_cycle_exact496 ..
  simp only [rawClass533,Bool.or_eq_true,parent,child]

def exactClassReport533 {s q} (c : OriginalClass533 s q) {l : SourceLedger502 c.headProblem}
    (t : G09Roster522 l 0 (visible485 c.headProblem)) (epoch : G09Epoch522)
    (signed : Option PreElection485) (conflict : Bool) : ClassReport533 :=
  ⟨q.occurrence,c.representative.val,c.positions.map (fun i => (i.val,wireOfRequest533 (originalKid533 c.frame i))),
    c.rows.map wireOfRow533,originalDecision533 (rawClass533 c) epoch signed t.rawOrdinals t.matchIds t.waiting conflict⟩

def checkMergedClass533 {s q} (c : OriginalClass533 s q) {l : SourceLedger502 c.headProblem}
    (t : G09Roster522 l 0 (visible485 c.headProblem)) (epoch : G09Epoch522)
    (signed : Option PreElection485) (conflict : Bool) (offered : ClassReport533) : Bool :=
  decide (offered = exactClassReport533 c t epoch signed conflict)

theorem compare_whole_merged_class_uses_its_exact_original_child_and_output_tapes533
    {s q} (c : OriginalClass533 s q) {l : SourceLedger502 c.headProblem}
    (t : G09Roster522 l 0 (visible485 c.headProblem)) (epoch : G09Epoch522)
    (signed : Option PreElection485) (conflict : Bool) (offered : ClassReport533) :
    checkMergedClass533 c t epoch signed conflict offered = true ↔
      offered = exactClassReport533 c t epoch signed conflict := by
  simp [checkMergedClass533]

/-- Fixed G19 scope in this cycle. The sources are typed supplied
original sites, the old entire settled G09 roster, the old signed gate,
and an independent bit for nonexistence of a fitting extension. The
claim is exact report/checker behaviour on this scope, not the global
source producer or a complete replacement of the old checker. -/
def G19Goal533 : Prop :=
  SourceSupply522 → ∀ (s : FullState) (q : Request) (c : OriginalClass533 s q)
    (l : SourceLedger502 c.headProblem) (t : G09Roster522 l 0 (visible485 c.headProblem))
    (epoch : G09Epoch522) (signed : Option PreElection485) (bit : Bool),
    (bit = true ↔ ClassConflict533 c) →
    (∀ offer, checkMergedClass533 c t epoch signed bit offer = true ↔
      offer = exactClassReport533 c t epoch signed bit) ∧
    ((exactClassReport533 c t epoch signed bit).result = .rawRootK2 ↔
      RootCycle s.base q ∨ RootCycle s.base c.headProblem.root) ∧
    (∀ keys, (exactClassReport533 c t epoch signed bit).result = .ambiguous keys ↔
      ¬ RootCycle s.base q ∧ ExactG09Ambiguity522 t epoch signed keys ⟨.ambiguous,.ambiguous,[]⟩) ∧
    ((exactClassReport533 c t epoch signed bit).result = .mergedChildConflict ↔
      ¬ RootCycle s.base q ∧ ¬ RootCycle s.base c.headProblem.root ∧ epoch = .stableFileEnd ∧
      signed = some (.allSafe t.rawOrdinals) ∧ t.waiting = false ∧ t.matchIds.length = 1 ∧ ClassConflict533 c)

theorem fixed_G19_on_the_original_class_and_the_independent_old_roster533 : G19Goal533 := by
  intro _ s q c l t epoch signed bit exactBit
  have safe : rawClass533 c = false ↔
      ¬ RootCycle s.base q ∧ ¬ RootCycle s.base c.headProblem.root := by
    have raw := class_raw_means_parent_or_actual_representative_root_cycle533 c
    constructor
    · intro no
      refine ⟨fun h => ?_,fun h => ?_⟩
      · have yes := raw.mpr (.inl h); rw [no] at yes; cases yes
      · have yes := raw.mpr (.inr h); rw [no] at yes; cases yes
    · rintro ⟨noneParent,noneChild⟩
      cases b : rawClass533 c
      · rfl
      · exact ((raw.mp b).elim noneParent noneChild).elim
  refine ⟨compare_whole_merged_class_uses_its_exact_original_child_and_output_tapes533 c t epoch signed bit,
    (original_raw_refusal_precedes_every_merged_child_guard533 ..).trans
      (class_raw_means_parent_or_actual_representative_root_cycle533 c),?_,?_⟩
  · intro keys
    change originalDecision533 .. = .ambiguous keys ↔ _
    rw [original_stable_ambiguity_is_exact_even_when_output_conflicts533,safe]
    have child : RootCycle s.base c.headProblem.root =
        GeneralDeclarativePriority321.RootRecurs c.headProblem.old.state.core.current.ordinary
          c.headProblem.old.root.demand := rfl
    rw [child]
    constructor
    · rintro ⟨⟨root,child⟩,e,sig,wait,count,equal⟩
      exact ⟨root,e,child,sig,wait,count,equal,rfl,rfl,rfl⟩
    · rintro ⟨root,e,child,sig,wait,count,equal,_,_,_⟩
      exact ⟨⟨root,child⟩,e,sig,wait,count,equal⟩
  · change originalDecision533 .. = .mergedChildConflict ↔ _
    rw [singleton_head_and_exact_conflict_are_both_needed_for_merged_child_rejection533,safe,exactBit]
    simp only [and_assoc]

end Yulang.MergedChild533
