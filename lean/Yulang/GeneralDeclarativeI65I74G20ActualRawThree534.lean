import Yulang.GeneralDeclarativeI65I74G20RawUnaryVisits534
import Yulang.GeneralDeclarativeI65I74G20NativeReadGoal534
import Yulang.GeneralDeclarativeI65I74NestedInvariantRead440
import Yulang.GeneralDeclarativeWitnessVarianceFixtures357

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
namespace Yulang.G20OriginalEnd534.ActualRawThree
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72.NestedInvariant440
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralDeclarativeWitnessSparseIntervals357 (names Compiled compile)
open GeneralDeclarativeWitnessSparseVariance357
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals
open PresenceNormalForm (Atom)
open CommonNominalFullCarrier (Ty Subtype nominal subtype_refl)
open CommonNominalFullDemand
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open GeneralDeclarativeI65.I72.NestedInvariant440
open GeneralDeclarativeI65.I72.List410 (ExactEscapeWire checkExactEscape)
open GeneralDeclarativeInspect321 (Visit variable_has_no_visit)
open GeneralDeclarativeGraphRows321 (structural literal_head)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open CommonRoleOutermostResolver (All₂)

def middleCov : Parameter := ⟨.value,.covariant⟩
def innerContra : Parameter := ⟨.value,.contravariant⟩
def modes : CommonDeclaredNominalInspection.Registry :=
  List.replicate 20 [] ++ [[middleCov],[inv]] ++ List.replicate 20 [] ++ [[innerContra]]

def loSlot (right : Bool) : Nat := if right then 33 else 31
def hiSlot (right : Bool) : Nat := if right then 34 else 32
def baseWindow (right : Bool) := nestedInner 42 (loSlot right) (hiSlot right)
def midWindow (right : Bool) := pointWrap 20 (baseWindow right)
def endpoint (right : Bool) := pointWrap 21 (midWindow right)
def pat : Pattern := .app 21 [.app 20 [.app 42 [.var 8]]]
def decl : Declaration := ⟨990,91,[pat],[],[],[]⟩
def bundle : InputBundle :=
  let rows : List Row :=
    [⟨20,some ⟨[.type],20⟩,.unclassified⟩,⟨21,some ⟨[.type],21⟩,.invariant⟩,
     ⟨42,some ⟨[.type],42⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨1,[⟨91,1,[]⟩]⟩,[decl]⟩

def env? : Option Environment := do
  let source := GeneralDeclarativeWitnessVarianceFixtures357.source
  let g ← GeneralDeclarativeWitnessSparseVariance357.compile source
  let r ← GeneralSourceMetadataBareBundle291.compile bundle
  pure ⟨3,2,0,source,g,r⟩

def env : Environment := env?.get (by decide +kernel)
def operand (a b : Nat) : Atom Nat := .tyLe (.var a) (.var b)
def facts : List (Atom Nat) :=
  [operand 31 32,operand 31 34,operand 33 32,operand 33 34,
   operand 31 31,operand 32 32,operand 33 31,operand 31 33,operand 34 32,operand 32 34,
   operand 31 35,operand 35 32,operand 1 3,operand 3 2]

def rawRows : List GeneralDeclarativeHead320.Equation :=
  [rawNominal 1 21 11, rawNominal 11 20 12, rawNominal 12 42 35,
   rawNominal 2 21 21, rawNominal 21 20 22, rawNominal 22 42 35]

def raw : GeneralDeclarativeHead320.State := ⟨⟨facts,[]⟩,rawRows⟩
def asked : Capture := ⟨1,3,2⟩
def gap : Capture := ⟨31,35,32⟩
def root : Request := ⟨[400],⟨91,[asked],[]⟩⟩
def oldLower : Origin := ⟨1,root.occurrence,endpoint false⟩
def oldUpper : Origin := ⟨2,root.occurrence,endpoint true⟩
def s : State := ⟨⟨env,raw,[]⟩,modes,[oldLower,oldUpper],[]⟩

def licensedLookup : Compiled env modes false (endpoint false) (endpoint true) :=
  (GeneralDeclarativeWitnessSparseIntervals357.compile env modes false (endpoint false) (endpoint true)).get
    (by decide +kernel)

private theorem bottomBound (i j : Bool) : operand (loSlot i) (hiSlot j) ∈ facts := by
  cases i <;> cases j <;> decide +kernel

def innerComparison (i j : Bool) : Compare raw modes true (baseWindow i) (baseWindow j) := by
  change Compare raw modes true
    (.nominal 42 [.inl (.interval (loTerm (loSlot i)) (loTerm (hiSlot i)))])
    (.nominal 42 [.inl (.interval (loTerm (loSlot j)) (loTerm (hiSlot j)))])
  exact .nominal (show modes[42]? = some [innerContra] from rfl) (.cons
    (.invariantValue (.ordinary (bottomBound i i)) (.ordinary (bottomBound j j))
      (.ordinary (bottomBound i j)) (.ordinary (bottomBound j i))) .nil)

def midComparison (i j : Bool) : Compare raw modes true (midWindow i) (midWindow j) :=
  .nominal (show modes[20]? = some [middleCov] from rfl)
    (.cons (.invariantValue (innerComparison i i) (innerComparison j j)
      (innerComparison i j) (innerComparison j i)) .nil)

def wholeComparison : Compare raw modes false (endpoint false) (endpoint true) :=
  .nominal (show modes[21]? = some [inv] from rfl)
    (.cons (.invariantValue (midComparison false false) (midComparison true true)
      (midComparison false true) (midComparison true false)) .nil)

private theorem wellEndpoints (b : Bool) : ContextWellFormed modes false (endpoint b) :=
  .nominal (show modes[21]? = some [inv] from rfl) (.cons (.valuePoint
    (.nominal (show modes[20]? = some [middleCov] from rfl) (.cons (.valuePoint
      (.nominal (show modes[42]? = some [innerContra] from rfl)
        (.cons (.valueInterval (.ordinary true _) (.ordinary true _)) (.nil true)))) (.nil true)))) (.nil false))

def comparisonReceipt : DeclaredComparison env raw modes false (endpoint false) (endpoint true) :=
  ⟨licensedLookup.authority,wellEndpoints false,wellEndpoints true,wholeComparison⟩

def window : ModeWindow s asked pat :=
  ⟨oldLower,oldUpper,.direct,.direct,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
    21,[.app 20 [.app 42 [.var 8]]],rfl,_,_,rfl,rfl,comparisonReceipt⟩

private theorem binder (b : Bool) : ValueBind s gap (.var (loSlot b)) (.var (hiSlot b)) := by
  cases b <;> exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def innerUse : Use env 42 1 := (readUse env 42 1).get (by decide +kernel)
def midUse : Use env 20 1 := (readUse env 20 1).get (by decide +kernel)
def outerUse : Use env 21 1 := (readUse env 21 1).get (by decide +kernel)
def bindAt (b : Bool) : Binding := .value 8 (.var (loSlot b)) (.var (hiSlot b))
def leaves (b : Bool) := [bindAt b,bindAt b]

def readInner (i j : Bool) : DeepRead s (fun _ => gap) true (.app 42 [.var 8])
    (baseWindow i) (baseWindow j) [bindAt i,bindAt j] := by
  exact .nominal (params := [innerContra]) innerUse rfl rfl (.cons (current := [bindAt i,bindAt j]) (later := [])
    (.invariantValue (left := [bindAt i]) (right := [bindAt j]) (.bind (binder i)) (.bind (binder j))) .nil)

def readMid (i j : Bool) : DeepRead s (fun _ => gap) true (.app 20 [.app 42 [.var 8]])
    (midWindow i) (midWindow j) (leaves i ++ leaves j) :=
  .nominal (params := [middleCov]) midUse rfl rfl
    (.cons (current := leaves i ++ leaves j) (later := [])
      (.invariantValue (left := leaves i) (right := leaves j) (readInner i i) (readInner j j)) .nil)

def readOuter : DeepRead s (fun _ => gap) false pat (endpoint false) (endpoint true)
    ((leaves false ++ leaves false) ++ (leaves true ++ leaves true)) :=
  .nominal (params := [inv]) outerUse rfl rfl
    (.cons (current := (leaves false ++ leaves false) ++ (leaves true ++ leaves true)) (later := [])
      (.invariantValue (left := leaves false ++ leaves false) (right := leaves true ++ leaves true)
        (readMid false false) (readMid true true)) .nil)

def originalSourceHead : SourceHead s root decl :=
  .ordered (fun _ => gap) (.cons (.declared window readOuter) .nil)

theorem older_mode_window_reads_two_original_endpoint_slots_at_three_levels :
    window.lower.slot = 1 ∧ window.upper.slot = 2 ∧ asked.center = 3 ∧
    asked.lower ≠ asked.upper ∧ window.lower.slot ≠ window.upper.slot ∧
    Nonempty (SourceHead s root decl) :=
  ⟨rfl,rfl,rfl,by decide,by decide,⟨originalSourceHead⟩⟩

private theorem boundsAll (t : Ty) : Subtype .bottom t ∧ Subtype t .top := by
  refine ⟨fun _ rank _ _ _ obs _ => probeAt_bottom rank obs,?_⟩
  intro depth rank env demand h obs target
  have p : ProbeAt Common.rowLe rank env .top obs := h obs target
  cases obs <;> cases rank <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]

def actualLeaf : Ty := nominal 90 []
def actualInner : Ty := nominal 42 [.inl actualLeaf]
def actualMiddle : Ty := nominal 20 [.inl actualInner]
def actualOuter : Ty := nominal 21 [.inl actualMiddle]

def fitModel : Model :=
  ⟨fun n => ((if n ∈ [31,33] then .bottom else if n ∈ [32,34] then .top
      else if n ∈ [1,2,3] then actualOuter else if n ∈ [11,21] then actualMiddle
      else if n ∈ [12,22] then actualInner else actualLeaf), Common.rowEmpty), fun _ => none,
    fun n => if n = 1 then some (endpoint false) else if n = 2 then some (endpoint true) else none⟩

theorem current_three_level_sample_has_a_fitting_model_and_no_native_center :
    Fits s fitModel ∧ fitModel.nativeSyntax asked.center = none := by
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,rfl⟩
  · intro a h
    change a ∈ facts at h
    simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact subtype_refl _ | exact (boundsAll _).1 | exact (boundsAll _).2
  · intro _ h; cases h
  · intro e h
    change e ∈ rawRows at h
    simp only [rawRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact eqv_refl _
  · intro _ h; cases h
  · intro x hx
    change x ∈ [oldLower,oldUpper] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> rfl


def rankSlot (n : Nat) : Nat :=
  if n = 1 then 1 else if n = 3 then 2 else if n = 2 then 3 else
  if n ∈ [31,33] then 4 else if n = 35 then 5 else if n ∈ [32,34] then 6 else
  if n = 11 then 7 else if n = 12 then 8 else if n = 21 then 9 else if n = 22 then 10 else 11

def escape (site : Nat) (below : List Nat) : ExactEscapeWire :=
  ⟨List.ofFn (fun n : Fin 37 => rankSlot n),List.ofFn (fun i : Fin 12 =>
    if i.val = rankSlot site then 0 else if i.val ∈ below.map rankSlot then 1 else 2)⟩

private theorem shapeAt {here key kid} (h : rawNominal here key kid ∈ rawRows) :
    structural raw here (.nominal key [kid]) := literal_head (s := raw)
      (exp := .nominal key [.variable kid]) h rfl

private theorem rawBranchStep {here key kid suffix stems}
    (atRow : rawNominal here key kid ∈ rawRows)
    (w : ExactEscapeWire) (clear : checkExactEscape raw here w = true)
    (all : raw.equations.all (coversEveryRawOuter w key kid) = true)
    (rest : RawUnaryRead (structural raw) kid suffix stems) :
    RawUnaryRead (structural raw) here (key::suffix) (here::stems) :=
  .step (shapeAt atRow) (raw_cover_reflects_every_actual_visit440 clear all) rest

theorem lower_raw_path_reads_all_three_original_nominals :
    RawUnaryRead (structural raw) 1 [21,20,42] [1,11,12] :=
  rawBranchStep (by decide +kernel) (escape 1 [11,12,35]) (by decide +kernel) (by decide +kernel)
    (rawBranchStep (by decide +kernel) (escape 11 [12,35]) (by decide +kernel) (by decide +kernel)
      (rawBranchStep (by decide +kernel) (escape 12 [35]) (by decide +kernel) (by decide +kernel)
        (.done 35)))

theorem upper_raw_path_reads_all_three_original_nominals :
    RawUnaryRead (structural raw) 2 [21,20,42] [2,21,22] :=
  rawBranchStep (by decide +kernel) (escape 2 [21,22,35]) (by decide +kernel) (by decide +kernel)
    (rawBranchStep (by decide +kernel) (escape 21 [22,35]) (by decide +kernel) (by decide +kernel)
      (rawBranchStep (by decide +kernel) (escape 22 [35]) (by decide +kernel) (by decide +kernel)
        (.done 35)))

private theorem lowerEscapes : ∀ n ∈ ([1,11,12] : List Nat),
    ∃ w : ExactEscapeWire, checkExactEscape raw n w = true := by
  intro n h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨escape 1 [11,12,35],by decide +kernel⟩
  · exact ⟨escape 11 [12,35],by decide +kernel⟩
  · exact ⟨escape 12 [35],by decide +kernel⟩

private theorem upperEscapes : ∀ n ∈ ([2,21,22] : List Nat),
    ∃ w : ExactEscapeWire, checkExactEscape raw n w = true := by
  intro n h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨escape 2 [21,22,35],by decide +kernel⟩
  · exact ⟨escape 21 [22,35],by decide +kernel⟩
  · exact ⟨escape 22 [35],by decide +kernel⟩

theorem raw_and_typed_evidence_use_both_original_three_level_paths :
    acceptsEndpoints s root decl ⟨990,0,0,1⟩ = true ∧
      checkCrossingRows s 31 32 33 34 ⟨0,1,2,3⟩ = true ∧
      (¬ GeneralDeclarativeInspect321.PatternK2 raw 1 (rawUnaryQuery 8 [21,20,42])) ∧
      (¬ GeneralDeclarativeInspect321.PatternK2 raw 2 (rawUnaryQuery 8 [21,20,42])) ∧
      Fits s fitModel ∧ Nonempty (SourceHead s root decl) ∧ fitModel.nativeSyntax asked.center = none :=
  ⟨by decide +kernel,by decide +kernel,
    checked_escapes_for_all_actual_stems_exclude_old_pattern_K2 lower_raw_path_reads_all_three_original_nominals lowerEscapes,
    checked_escapes_for_all_actual_stems_exclude_old_pattern_K2 upper_raw_path_reads_all_three_original_nominals upperEscapes,
    current_three_level_sample_has_a_fitting_model_and_no_native_center.1,⟨originalSourceHead⟩,
    current_three_level_sample_has_a_fitting_model_and_no_native_center.2⟩

end Yulang.G20OriginalEnd534.ActualRawThree
