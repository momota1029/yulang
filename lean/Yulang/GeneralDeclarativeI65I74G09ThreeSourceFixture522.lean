import Yulang.GeneralDeclarativeI65I74G09OriginalSourceTape522
import Yulang.GeneralDeclarativeI65I74G09SignedAmbiguity522
import Yulang.GeneralDeclarativeI65I74G08OpenFootprintFixture519
import Yulang.GeneralDeclarativeI65I74X6AmbiguousEntry417

set_option maxHeartbeats 56000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open WholeMerge517.Fixture (singletonOriginalClass519)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 AuthoredCandidate DeepHead B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeWitnessConstructorModes357 (Use readUse)
open ResidualScope508 (requestEq509)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry point)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CandidateTape485
open PlainMerged416 (variantRow416 originX6)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

def g09WrittenWhole522 : PlainTagTree517 := .merge (.binder 8) (.merge (.binder 13) (.binder 15))
def g09MergedDecl522 : Declaration :=
  ⟨57,7,[authoredPlainTagTree517 20 g09WrittenWhole522],[],[⟨90,70,.var 8⟩],[]⟩
def g09GroundDecl522 : Declaration :=
  ⟨58,7,[.variant 20 (.app 9 [])],[],[⟨91,70,.app 10 []⟩],[]⟩
def g09SingleDecl522 : Declaration :=
  ⟨59,7,[.variant 20 (.var 22)],[],[⟨92,70,.var 22⟩],[]⟩
def g09Order522 (rev : Bool) : List Declaration :=
  if rev then [g09SingleDecl522,g09GroundDecl522,g09MergedDecl522]
  else [g09MergedDecl522,g09GroundDecl522,g09SingleDecl522]
def g09Surface522 (rev : Bool) : InputBundle :=
  let tags : List Row := [⟨9,some ⟨[],9⟩,.primitive .exactEmpty⟩,
    ⟨10,some ⟨[],10⟩,.primitive (.scalar .str)⟩]
  ⟨⟨.absent,tags⟩,⟨.absent,tags⟩,⟨1,[⟨7,1,[(70,none)]⟩]⟩,g09Order522 rev⟩
def g09Environment522 (rev : Bool) := (prepare (g09Surface522 rev)).get (by cases rev <;> decide +kernel)
def g09TagRow522 : Equation := variantRow416 0 20 1
def g09GroundRow522 : Equation := ⟨1,.primitive .exactEmpty []⟩
def g09Core522 (rev : Bool) : GeneralDeclarativeI65.State :=
  ⟨⟨g09Environment522 rev,⟨⟨[],[]⟩,[g09TagRow522,g09GroundRow522]⟩,[]⟩,[],
    [⟨0,[44],originX6 20 1⟩,⟨1,[44,0],(.ordinary .exactEmpty)⟩],[]⟩
def g09Target522 (b : Bool) : Nat := if b then 81 else 80
def g09Seek522 (target : Bool) : I72.Request := ⟨[61],⟨7,[point 0],[⟨70,g09Target522 target⟩]⟩⟩

def g09MergedOutput522 : Body := .explicit ⟨90,70,.var 8⟩
def g09GroundOutput522 : Body := .explicit ⟨91,70,.app 10 []⟩
def g09SingleOutput522 : Body := .explicit ⟨92,70,.var 22⟩
def g09StrUse522 (rev : Bool) : Use (g09Core522 rev).current.environment 10 0 :=
  (readUse _ 10 0).get (by cases rev <;> decide +kernel)
def g09StrPlan522 (rev : Bool) : B6MixedRhs401 (g09Core522 rev) false
    (normalize (bodyPattern g09GroundOutput522)) :=
  .scalar 10 .str (g09StrUse522 rev) (by cases rev <;> rfl)

def g09B6Atlas522 (rev : Bool) : B6OccurrenceAtlas401 (g09Core522 rev) :=
  ⟨fun q raw k body =>
    letI := requestEq509
    if (q = g09Seek522 false ∨ q = g09Seek522 true) ∧ k.val = 0 then
      if first : g09MergedOutput522 = body then
        if raw = (if rev then 2 else 0) then some (first ▸
          (show B6MixedRhs401 _ false (normalize (bodyPattern g09MergedOutput522)) from .binder 8 ())) else none
      else if second : g09GroundOutput522 = body then
        if raw = 1 then some (second ▸ g09StrPlan522 rev) else none
      else if third : g09SingleOutput522 = body then
        if raw = (if rev then 0 else 2) then some (third ▸
          (show B6MixedRhs401 _ false (normalize (bodyPattern g09SingleOutput522)) from .binder 22 ())) else none
      else none
    else none⟩

def g09State522 (rev : Bool) : I72.State := ⟨g09Core522 rev,g09B6Atlas522 rev⟩
def g09Problem522 (rev : Bool) (target : Bool) : FullProblem :=
  liftProblem ⟨g09State522 rev,g09Seek522 target⟩

def g09Table522 : Table := ⟨[g09TagRow522,g09GroundRow522],[],[]⟩
def g09Attached522 (rev : Bool) : Attached (g09Core522 rev).current.ordinary g09Table522 :=
  (attach _ _).get (by cases rev <;> decide +kernel)
def g09Ledger522 (rev : Bool) (target : Bool) : SourceLedger502 (g09Problem522 rev target) where
  done := (· ∈ g09Table522.released)
  backed := support (g09Attached522 rev)
  table := g09Table522
  frames := []
  tableAttached := ⟨g09Attached522 rev⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (g09Attached522 rev) e).symm

theorem g09MergedReady522 (rev : Bool) :
    DeclarationReady (authoredRegistry (g09Core522 rev).current) g09MergedDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by cases rev <;> decide +kernel))
      (by cases rev <;> decide +kernel)
theorem g09GroundReady522 (rev : Bool) :
    DeclarationReady (authoredRegistry (g09Core522 rev).current) g09GroundDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by cases rev <;> decide +kernel))
      (by cases rev <;> decide +kernel)
theorem g09SingleReady522 (rev : Bool) :
    DeclarationReady (authoredRegistry (g09Core522 rev).current) g09SingleDecl522 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by cases rev <;> decide +kernel))
      (by cases rev <;> decide +kernel)

def g09PlainOrdinal522 (rev : Bool) : Nat := if rev then 2 else 0
def g09PlainFrame522 (rev : Bool) (target : Bool) : AuthoredBodyFrame393 (g09Core522 rev) (g09Seek522 target) :=
  ⟨g09PlainOrdinal522 rev,g09MergedDecl522,by cases rev <;> rfl,
    by cases rev <;> cases target <;> decide +kernel,unusedPlacement403,fun _ => point 1⟩
def g09PlainReport522 (rev : Bool) : G08PlainReport521 :=
  ⟨g09PlainOrdinal522 rev,⟨20,0,g09PlainOrdinal522 rev,[44],writtenCopies517 g09WrittenWhole522 (point 1)⟩⟩

def g09RealGrouped522 (rev : Bool) (target : Bool) :
    GroupedG09Match522 (g09Ledger522 rev target) (g09PlainOrdinal522 rev) (g09PlainOrdinal522 rev) g09MergedDecl522 where
  frame := g09PlainFrame522 rev target
  original := ⟨rfl,rfl⟩
  ready := g09MergedReady522 rev
  reports := [.inl (g09PlainReport522 rev)]
  nonempty := Nat.zero_lt_succ _
  actualCount := rfl
  writtenCount := rfl
  tape := (readOrderedFrozenGroups521 (g09Ledger522 rev target) (g09PlainFrame522 rev target) (g09PlainOrdinal522 rev)
    0 [(.inl (g09PlainReport522 rev),[1,1,1,0])]).get (by cases rev <;> cases target <;> decide +kernel)

theorem g09GroundDeepHead522 (rev : Bool) :
    DeepHead (g09Core522 rev) (fun _ => point 1) (point 0) (.variant 20 (.app 9 [])) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.primitive .exactEmpty []),
    ?_,.direct (.structural ?_)⟩
  · cases rev <;> rfl
  exact .variant (show g09TagRow522 ∈ (g09Core522 rev).current.ordinary.equations from List.mem_cons_self)
    (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (show g09GroundRow522 ∈ (g09Core522 rev).current.ordinary.equations from List.mem_cons_of_mem _ List.mem_cons_self)
      (fun i => Fin.elim0 i))

theorem g09SingleDeepHead522 (rev : Bool) :
    DeepHead (g09Core522 rev) (fun _ => point 1) (point 0) (.variant 20 (.var 22)) := by
  refine .ordinary ⟨⟨.refl _, .refl _⟩,.variant 20 (.variable 22),
    rfl,.direct (.structural ?_)⟩
  exact .variant (show g09TagRow522 ∈ (g09Core522 rev).current.ordinary.equations from List.mem_cons_self)
    (.capture (.refl _) (.refl _))

def g09GroundCandidate522 (rev : Bool) (target : Bool) : AuthoredCandidate (g09Core522 rev) (g09Seek522 target) g09GroundDecl522 :=
  ⟨by cases rev <;> cases target <;> decide +kernel,
    (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by cases rev <;> decide +kernel),
    (g09GroundReady522 rev).signature,.ordered _ (.cons (g09GroundDeepHead522 rev) .nil)⟩
def g09SingleCandidate522 (rev : Bool) (target : Bool) : AuthoredCandidate (g09Core522 rev) (g09Seek522 target) g09SingleDecl522 :=
  ⟨by cases rev <;> cases target <;> decide +kernel,
    (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by cases rev <;> decide +kernel),
    (g09SingleReady522 rev).signature,.ordered _ (.cons (g09SingleDeepHead522 rev) .nil)⟩

def g09ThreeRead522 (rev : Bool) (target : Bool) (skipGround : Bool := false) :
    G09OriginalReader522 (g09Ledger522 rev target) := fun i raw d _ =>
  if p : i = g09PlainOrdinal522 rev ∧ raw = g09PlainOrdinal522 rev ∧ d = g09MergedDecl522 then
    some (p.1.symm ▸ p.2.1.symm ▸ p.2.2.symm ▸
      Assessment522.groupedMatch (g09RealGrouped522 rev target))
  else if p : d = g09GroundDecl522 then
    if skipGround then none else some (.originalMatch (.legacy (p.symm ▸ g09GroundCandidate522 rev target)))
  else if p : d = g09SingleDecl522 then
    some (.originalMatch (.legacy (p.symm ▸ g09SingleCandidate522 rev target)))
  else none

def g09ThreeRoster522 (rev : Bool) (target : Bool) (skipGround : Bool := false) :=
  readG09OriginalRoster522 (g09ThreeRead522 rev target skipGround) 0 (visible485 (g09Problem522 rev target))

def g09TripletModel522 (target : Bool) : I72.Model :=
  ⟨fun n => (if n = 0 then CommonNominalFullCarrier.variant 20 .exactEmpty else
    if n = g09Target522 target then .base .str else .exactEmpty,Common.rowEmpty),
    fun _ => none,fun n => if n = 0 then some (originX6 20 1) else
      if n = 1 then some (.ordinary .exactEmpty) else none⟩

theorem all_three_original_heads_use_one_real_source_model_even_with_an_associated_output_request522
    (rev : Bool) (target : Bool) :
    Fits (g09State522 rev) (g09TripletModel522 target) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ no; cases no
  · intro _ no; cases no
  · intro e seen
    change e ∈ [g09TagRow522,g09GroundRow522] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    have diff : (1 : Nat) ≠ g09Target522 target := by cases target <;> decide
    rcases seen with rfl|rfl
    · change CommonNominalFullCarrier.Equivalent
        (CommonNominalFullCarrier.variant 20 .exactEmpty)
        (CommonNominalFullCarrier.variant 20 ((g09TripletModel522 target).assignment 1).1)
      simp [g09TripletModel522,diff,eqv_refl]
    · change CommonNominalFullCarrier.Equivalent ((g09TripletModel522 target).assignment 1).1 .exactEmpty
      simp [g09TripletModel522,diff,eqv_refl]
  · intro _ no; cases no
  · intro row seen
    change row ∈ [_,_] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl <;> rfl


def g09Checked522 (rev : Bool) : CheckedTable (g09Core522 rev).current :=
  ⟨g09Order522 rev,fun d h => by
    have atOne : d = g09MergedDecl522 ∨ d = g09GroundDecl522 ∨ d = g09SingleDecl522 := by
      cases rev <;> simp [g09Order522] at h
      · exact h
      · rcases h with rfl|rfl|rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    rcases atOne with rfl|rfl|rfl
    · exact g09MergedReady522 rev
    · exact g09GroundReady522 rev
    · exact g09SingleReady522 rev⟩

def g09Positions522 : Positions 4 :=
  ⟨#v[⟨.logical 0,0⟩,⟨.logical 1,1⟩,⟨.rowPos 0 [],0⟩,⟨.rowPos 1 [],1⟩],
    [.variant 20,.exactEmpty],
    #v[singletonOriginalClass519 0,singletonOriginalClass519 1,
      singletonOriginalClass519 0,singletonOriginalClass519 1]⟩

def g09Rel522 : List (Fin 4 × Fin 4) :=
  [(0,0),(0,2),(2,0),(2,2),(1,1),(1,3),(3,1),(3,3)]

def g09Permit522 (_ : Nat) (_ : CandidateVisitKey485 4) : Bool := true

def g09ThreeSigned522 (rev target : Bool) :=
  produceOpenSignedReceipt519 (g09Problem522 rev target) (g09Checked522 rev) g09Positions522 g09Rel522 g09Permit522

def g09ThreeBits522 (rev target : Bool) : Option (List (Nat × Bool)) := do
  let (coords,receipt) ← g09ThreeSigned522 rev target
  readOpenSignedRoster519 (g09Problem522 rev target) (g09Checked522 rev) g09Positions522
    g09Rel522 coords g09Permit522 receipt

theorem all_three_heterogeneous_candidates_are_actual_distinct_hits_at_original_slots522 :
    (g09ThreeRoster522 false false).map (fun t => (t.rawOrdinals,t.canonicalIds,t.waiting)) =
      some ([0,1,2],[57,58,59],false) ∧
    (g09ThreeRoster522 true false).map (fun t => (t.rawOrdinals,t.canonicalIds,t.waiting)) =
      some ([0,1,2],[59,58,57],false) := by
  decide +kernel



theorem the_actual_signed_receipt_scans_all_three_original_source_slots_before_ambiguity522 :
    g09ThreeBits522 false false = some [(0,false),(1,false),(2,false)] ∧
      g09ThreeBits522 true true = some [(0,false),(1,false),(2,false)] := by
  decide +kernel

def runG09Triplet522 (rev target : Bool) (epoch : G09Epoch522) (ids : List Nat)
    (r : Checker408.Result := X6Ambiguous417.report417)
    (skipGround : Bool := false) (truncateSigned : Bool := false) : Bool :=
  ((g09ThreeSigned522 rev target).map fun (coords,receipt) =>
    checkOriginalSignedG09Ambiguity522 (g09ThreeRead522 rev target skipGround) epoch
      (g09Checked522 rev) g09Positions522 g09Rel522 coords g09Permit522
      (if truncateSigned then {receipt with authoredTape := receipt.authoredTape.take 2} else receipt)
      ids r).getD false

theorem actual_three_way_ambiguity_survives_the_reverse_original_order_and_output_target_change522 :
    runG09Triplet522 false false .stableFileEnd [57,58,59] = true ∧
    runG09Triplet522 false true .stableFileEnd [57,58,59] = true ∧
    runG09Triplet522 true false .stableFileEnd [59,58,57] = true ∧
    runG09Triplet522 true true .stableFileEnd [59,58,57] = true := by
  decide +kernel

theorem duplicate_import_names_an_old_slot_list_or_an_unread_candidate_cannot_be_a_stable_diagnostic522 :
    runG09Triplet522 false false .stableFileEnd [57,57,58,59] = false ∧
    runG09Triplet522 false false .stableFileEnd [57,58] = false ∧
    runG09Triplet522 true false .stableFileEnd [57,58,59] = false ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59] X6Ambiguous417.report417 true false = false ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59] X6Ambiguous417.report417 false true = false := by
  decide +kernel

theorem an_actual_three_way_ambiguity_is_not_a_provisional_error_or_a_selected_output522 :
    runG09Triplet522 false false .provisional [57,58,59] = false ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59] (Check408.nullaryReport g09GroundDecl522) = false ∧
    runG09Triplet522 false false .stableFileEnd [57,58,59]
      {X6Ambiguous417.report417 with writes :=
        [⟨[61],1,0,⟨70,80⟩,.explicit ⟨91,70,.app 10 []⟩,.node 6 [10] []⟩]} = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
