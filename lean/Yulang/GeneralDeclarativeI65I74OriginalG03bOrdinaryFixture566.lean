import Yulang.GeneralDeclarativeI65I74OriginalG03bModelBoundary566
import Yulang.GeneralDeclarativeI65I74OriginalG03bSlotTransport566

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.Fixture566
open Yulang.GeneralDeclarativeI65
open RetainedFull445
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open List410 (listPoint410 invariantValue410 ExactEscapeWire)
open WhereSites450 (ParentWire ParentSelection readParentChoice)
open WhereSites450.OriginalCohorts451 (ActualPoint ExactPairWire exact_raw_pair_false450)
open PresenceNormalForm (Atom)
open GeneralDeclarativeCaptureClosure320 (withOrdinary)
open GeneralDeclarativeMergeCenters324 (centerPair)
open SourceSupport502 (OriginalFiniteSourceStage561 AuthoredEquationEvent561)

/-- Same authored list-header shape as the old C453 boundary; the ordinary
payload rows below are a new normalized variant fixture, not the C453
nominal rows. There is no nominal child in the ordinary after graph. -/
def listSource : Source 2 1 0 :=
  ⟨[⟨90,[(.value,0)]⟩],
    (fun node => if node.val = 0 then .union .emptyRecord (.pair (.inr 0) (.inl 1))
      else .nominal 90 [.inl (.inr 0)]),fun _ => 0⟩

def w1 : Clause := ⟨60,8,[.var 11],[]⟩
def w6 : Clause := ⟨61,8,[.var 12],[]⟩
def w4 : Clause := ⟨62,8,[.var 13],[]⟩
def authoredParent : Declaration :=
  ⟨89,7,[.app 90 [.var 11],.app 90 [.var 12],.app 90 [.var 13]],[w1,w6,w4],[],[]⟩

def surface : InputBundle :=
  let rows : List Row := [⟨90,some ⟨[.type],90⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,3,[]⟩,⟨8,1,[]⟩]⟩,[authoredParent]⟩

def edge (owner child : Nat) : Equation := ⟨owner,.variant 33 (.variable child)⟩
def self (p : Nat) : Atom Nat := .tyLe (.var p) (.var p)
def before : RawState565 :=
  ⟨⟨[self 1,self 6,self 4,self 2],[]⟩,[edge 0 1,edge 5 6,edge 7 4,edge 1 1,edge 6 1,edge 4 2]⟩

def after : RawState565 := withOrdinary before (centerPair 1 6)

def roots : List Origin :=
  [⟨0,[42],listPoint410 90 1⟩,⟨5,[43],listPoint410 90 6⟩,⟨7,[44],listPoint410 90 4⟩,
   ⟨4,[45],listPoint410 90 2⟩,⟨6,[46],listPoint410 90 1⟩]

def pOpt : Option FullProblem := do
  let graph ← compile listSource
  let author ← GeneralSourceMetadataBareBundle291.compile surface
  let env : Environment := ⟨2,1,0,listSource,graph,author⟩
  let state : GeneralDeclarativeI65.State :=
    ⟨⟨env,before,[]⟩,List.replicate 90 [] ++ [[invariantValue410]],roots,[]⟩
  let atlas : B6OccurrenceAtlas401 state := ⟨fun _ _ _ _ => none⟩
  pure (liftProblem ⟨⟨state,atlas⟩,⟨[27,31],⟨7,[point 0,point 5,point 7],[]⟩⟩⟩)

def p : FullProblem := pOpt.get (by decide +kernel)

def cut (xs : List Nat) : ExactEscapeWire := ⟨List.range 8,xs⟩
def parentWire : ParentWire :=
  ⟨[0,1,2],[cut [0,1,2,2,2,2,1,2],cut [2,1,2,2,2,0,1,2],cut [2,2,1,2,1,2,2,0]]⟩

def parentOpt : Option (ParentSelection p.old) :=
  (readParentChoice p.old authoredParent (by rfl) parentWire).map (⟨authoredParent,·⟩)

def parent : ParentSelection p.old := parentOpt.get (by decide +kernel)

def left : I72.Request := ⟨[27,31,0],⟨8,[point 1],[]⟩⟩
def right : I72.Request := ⟨[27,31,1],⟨8,[point 6],[]⟩⟩
def third : I72.Request := ⟨[27,31,2],⟨8,[point 4],[]⟩⟩
def leftPoint : ActualPoint left := ⟨1,rfl⟩
def rightPoint : ActualPoint right := ⟨6,rfl⟩
def thirdPoint : ActualPoint third := ⟨4,rfl⟩

theorem originals_at_roster566 :
    parent.children = [left,right,third] := by rfl

def leftAuthor : AuthoredEquationEvent561 p := ⟨3,edge 1 1,rfl⟩
def rightAuthor : AuthoredEquationEvent561 p := ⟨4,edge 6 1,rfl⟩

/-- Independent two-row author tape. There are no producer or completion
events here; the raw coordinates are checked before running the checker. -/
def stage : OriginalFiniteSourceStage561 p :=
  ⟨[leftAuthor,rightAuthor],[],[],by simp,[],[],[]⟩

theorem before_not_alias566 : ¬ GeneralDeclarativeLowerKnown321.Alias before 1 6 := by
  intro h
  exact (exact_raw_pair_false450 before (8,1) (8,6)).mp
    ⟨.separate (cut (List.range 8)),by decide +kernel⟩ ⟨rfl,h⟩

def applied : AppliedOriginalCentrePair565 p stage parent before after where
  beforeExact := rfl
  leftOrdinal := 0
  rightOrdinal := 1
  different := by decide +kernel
  left := left
  right := right
  leftOriginal := rfl
  rightOriginal := rfl
  sameRole := rfl
  leftPoint := leftPoint
  rightPoint := rightPoint
  leftAuthor := leftAuthor
  rightAuthor := rightAuthor
  leftOnTape := List.mem_cons_self
  rightOnTape := List.mem_cons_of_mem _ List.mem_cons_self
  rhs := .variant 33 (.variable 1)
  leftIs := rfl
  rightIs := rfl
  notSamePhase := before_not_alias566
  applied := rfl

theorem before_closed566 : ClosedOrdinaryPhase565 before := by
  constructor
  · intro a atRaw
    change a ∈ [self 1,self 6,self 4,self 2] at atRaw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRaw
    rcases atRaw with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · intro r atRaw
    change r ∈ [edge 0 1,edge 5 6,edge 7 4,edge 1 1,edge 6 1,edge 4 2] at atRaw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRaw
    rcases atRaw with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Or.inr ⟨_,rfl,.variant _ _⟩

theorem after_closed566 : ClosedOrdinaryPhase565 after := by
  constructor
  · intro a atRaw
    change a ∈ [self 1,self 6,self 4,self 2,.tyLe (.var 6) (.var 1),.tyLe (.var 1) (.var 6)] at atRaw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRaw
    rcases atRaw with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · exact before_closed566.equations

def beforeGraph : FreshAfterGraph565 := readFreshAfterGraph566 parent before
def afterGraph : FreshAfterGraph565 := readFreshAfterGraph566 parent after

-- Input slots after four old comparisons and the two actual added ones.
def oldOne : List ReturnHop565 := [.structural 7]
def newOne : List ReturnHop565 := [.structural 9]
def newSix : List ReturnHop565 := [.structural 10,.pairedBounds [5] [4]]

theorem real_after_wire_controls566 :
    checkOriginalReturn566 beforeGraph 0 oldOne = true ∧
    checkOriginalReturn566 beforeGraph 1 [.structural 8] = false ∧
    checkOriginalReturn566 afterGraph 0 newOne = true ∧
    checkOriginalReturn566 afterGraph 1 newSix = true ∧
    checkOriginalReturn566 afterGraph 1 [.structural 10,.pairedBounds [5] []] = false ∧
    checkOriginalReturn566 afterGraph 1 [.structural 10,.pairedBounds [4] [5]] = false ∧
    checkOriginalReturn566 afterGraph 1 [.pairedBounds [4] [5],.pairedBounds [5] [4]] = false ∧
    checkOriginalReturn566 afterGraph 2 newSix = false ∧
    checkOriginalReturn566 afterGraph 3 newSix = false := by decide +kernel

theorem new_actual_root_has_legacy_after_cycle566 :
    GeneralDeclarativeK2Alias321.AliasCycle after (GeneralDeclarativeGraphRows321.observed after) 6 :=
  (original_child_return566 parent after after_closed566 1 right rightPoint rfl).mp
    ⟨newSix,real_after_wire_controls566.2.2.2.1⟩

theorem before_six_not_legacy_cycle566 :
    ¬ GeneralDeclarativeK2Alias321.AliasCycle before (GeneralDeclarativeGraphRows321.observed before) 6 :=
  SplitEscape446.checked_split_escape_excludes_exact_raw_K2446
    (s := before) (site := 6) (w := cut [2,1,2,2,2,2,0,2]) (by decide +kernel)

theorem third_still_not_legacy_cycle566 :
    ¬ GeneralDeclarativeK2Alias321.AliasCycle after (GeneralDeclarativeGraphRows321.observed after) 4 :=
  SplitEscape446.checked_split_escape_excludes_exact_raw_K2446
    (s := after) (site := 4) (w := ⟨[0,1,2,3,4,5,1,7],[2,2,1,2,0,2,2,2]⟩)
    (by decide +kernel)

/-- Independent reader control, not submitted as a closed-phase input. It
includes a nominal row to confirm the finite reader filters that row's
children, and a duplicate record label to check the old live-slot order. -/
def geometryControl : RawState565 :=
  ⟨⟨[.tyLe (.var 10) (.var 11),.tyLe (.var 10) (.var 11)],[(10,11),(11,12)]⟩,
    [⟨30,.variable 31⟩,⟨32,.primitive .emptyRecord []⟩,
      ⟨33,.record 70 (.variable 40) (.record 70 (.variable 71)
        (.record 72 (.variable 41) (.primitive .emptyRecord [])))⟩,
      ⟨34,.nominal 90 [.variable 99]⟩]⟩

theorem actual_reader_physical_slot_controls566 :
    freshEdges566 geometryControl =
      [⟨10,11,.interval 0⟩,⟨11,12,.interval 1⟩,
       ⟨10,11,.comparison 0⟩,⟨10,11,.comparison 1⟩,
       ⟨30,31,.alias 0 false⟩,⟨31,30,.alias 0 true⟩,
       ⟨33,40,.structural 2 0⟩,⟨33,41,.structural 2 1⟩] ∧
    32 ∈ (readFreshAfterGraph566 parent geometryControl).nodes ∧
    34 ∈ (readFreshAfterGraph566 parent geometryControl).nodes ∧
    71 ∉ (readFreshAfterGraph566 parent geometryControl).nodes ∧
    99 ∉ (readFreshAfterGraph566 parent geometryControl).nodes ∧
    readBoundEnd566 (readFreshAfterGraph566 parent geometryControl) 10 [0,1] = some 12 ∧
    readBoundEnd566 (readFreshAfterGraph566 parent geometryControl) 12 [1,0] = none ∧
    readBoundEnd566 (readFreshAfterGraph566 parent geometryControl) 30 [4] = none := by decide +kernel

open CommonNominalFullCarrier (Ty Equivalent observeTy)
open GeneralNominalCenteredHeadMatExpressions (value)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralDeclarativeHead320 (Models)
open GeneralNominalCommonBridge (Assignment)

def wrap (t : Ty) : Ty := value (fun _ _ => t) .actual (.variant 33 (.variable 0))

def recursivePayload : CommonNominalSyntax.State Common.Row := .block [.variant 33 (.inl 0)] 0
def nu : Ty := .variant 33 recursivePayload
def scalar : Ty := .base .bool

theorem fixture_recursive_payload_unfolds566 : Equivalent nu (wrap nu) := by
  have same (depth : Nat) : observeTy depth nu = observeTy depth (wrap nu) := by
    cases depth <;> rfl
  constructor
  · intro d
    rw [← same d]
    exact CommonNominalFullDemand.producerLe_refl _
  · intro d
    rw [same d]
    exact CommonNominalFullDemand.producerLe_refl _

def actualRawAssignment : Assignment :=
  fun n => ((if n = 2 then scalar
    else if n = 4 then wrap scalar else if n = 7 then wrap (wrap scalar) else nu),Common.rowEmpty)

theorem fixture_before_has_raw_model566 : Models before actualRawAssignment := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a used
    change a ∈ [self 1,self 6,self 4,self 2] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl <;> exact CommonNominalFullCarrier.subtype_refl _
  · intro _ absent
    cases absent
  · intro row used
    change row ∈ [edge 0 1,edge 5 6,edge 7 4,edge 1 1,edge 6 1,edge 4 2] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fixture_recursive_payload_unfolds566
    · exact fixture_recursive_payload_unfolds566
    · exact eqv_refl _
    · exact fixture_recursive_payload_unfolds566
    · exact fixture_recursive_payload_unfolds566
    · exact eqv_refl _

/-- A concrete shared raw model survives the handoff while the exact raw
K2 conclusion for original request ordinal 1 changes from absent to present.
This is not a claim about all-modes FitsFull for this small fixture. -/
theorem same_actual_raw_model_and_new_return566 :
    Models before actualRawAssignment ∧ Models after actualRawAssignment ∧
      (∀ m, Models after m ↔ Models before m) ∧
      (¬ GeneralDeclarativeK2Alias321.AliasCycle before (GeneralDeclarativeGraphRows321.observed before) 6) ∧
      GeneralDeclarativeK2Alias321.AliasCycle after (GeneralDeclarativeGraphRows321.observed after) 6 := by
  refine ⟨fixture_before_has_raw_model566,
    (actual_original_phase_models_iff566 applied actualRawAssignment).mpr fixture_before_has_raw_model566,
    actual_original_phase_models_iff566 applied,before_six_not_legacy_cycle566,
    new_actual_root_has_legacy_after_cycle566⟩

theorem same_old_ordinal_requires_actual_slot_translation566 :
    checkOriginalReturn566 afterGraph 0 oldOne = false ∧
    checkOriginalReturn566 afterGraph 0
      (oldOne.map (renameReturnHop566 (shiftOldSlot566 before))) = true := by
  exact ⟨by decide +kernel,
    checked_positive_transports_at_pair566 parent before 1 6 0 oldOne real_after_wire_controls566.1⟩

theorem all_new_six_positive_wires_name_a_new_comparison566 (wire : List ReturnHop565)
    (h : checkOriginalReturn566 afterGraph 1 wire = true) :
    4 ∈ wire.flatMap returnHopSlots566 ∨ 5 ∈ wire.flatMap returnHopSlots566 := by
  apply newly_positive_names_inserted_comparison566 parent before 1 6 1 wire _ h
  intro oldWire checked
  exact before_six_not_legacy_cycle566
    ((original_child_return566 parent before before_closed566 1 right rightPoint rfl).mp ⟨oldWire,checked⟩)

/-- The fixed theorem is usable at this exact actual handoff, rather than
merely having an empty quantified domain. -/
theorem fixed_goal_applies_to_actual_after566 :
    ∃ g : FreshAfterGraph565, ExactFreshAfterGraph565 parent after g ∧
        ∃ check : Nat → List ReturnHop565 → Bool,
          (∀ i wire, check i wire = true ↔
            ∃ (q : I72.Request) (a : ActualPoint q), g.originals[i]? = some (i,q) ∧
              ListedReturnWalk565 g a.center a.center true wire) ∧
          ∀ (i : Nat) (q : I72.Request) (a : ActualPoint q), parent.children[i]? = some q →
            ((∃ wire, check i wire = true) ↔
              GeneralDeclarativeK2Alias321.AliasCycle after (GeneralDeclarativeGraphRows321.observed after) a.center) :=
  fixed_original_g03b_phase_goal_holds566 p stage parent before after applied before_closed566 after_closed566

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.Fixture566
