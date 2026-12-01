import Yulang.GeneralDeclarativeI65I74G20ExactCrossingRows534
import Yulang.GeneralDeclarativeWitnessVarianceFixtures357

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
namespace Yulang.G20OriginalEnd534.ActualThree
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
def bundle (ds : List Declaration := [decl]) : InputBundle :=
  let rows : List Row :=
    [⟨20,some ⟨[.type],20⟩,.unclassified⟩,⟨21,some ⟨[.type],21⟩,.invariant⟩,
     ⟨42,some ⟨[.type],42⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨1,[⟨91,1,[]⟩]⟩,ds⟩

def env? : Option Environment := do
  let source := GeneralDeclarativeWitnessVarianceFixtures357.source
  let g ← GeneralDeclarativeWitnessSparseVariance357.compile source
  let r ← GeneralSourceMetadataBareBundle291.compile (bundle [decl])
  pure ⟨3,2,0,source,g,r⟩

def env : Environment := env?.get (by decide +kernel)
def operand (a b : Nat) : Atom Nat := .tyLe (.var a) (.var b)
def facts : List (Atom Nat) :=
  [operand 31 32,operand 31 34,operand 33 32,operand 33 34,
   operand 31 31,operand 32 32,operand 33 31,operand 31 33,operand 34 32,operand 32 34,
   operand 31 35,operand 35 32,operand 1 3,operand 3 2]

def raw : GeneralDeclarativeHead320.State := ⟨⟨facts,[]⟩,[]⟩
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

def fitModel : Model :=
  ⟨fun n => ((if n ∈ [1,31,33] then .bottom else if n ∈ [2,32,34] then .top
      else nominal 90 []), Common.rowEmpty), fun _ => none,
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
  · intro _ h; cases h
  · intro _ h; cases h
  · intro x hx
    change x ∈ [oldLower,oldUpper] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> rfl
def endpointTape : EndpointTape := ⟨990,0,0,1⟩
def crossingTape : CrossingRows := ⟨0,1,2,3⟩
def wrongIssuer : State := {s with origins := [oldLower,{oldUpper with issuer := [401]}]}
def sameOuterSlot : State := {s with origins := [oldLower,{oldUpper with slot := oldLower.slot}]}

theorem exact_three_level_native_sites_and_four_original_rows :
    acceptsEndpoints s root decl endpointTape = true ∧
      checkCrossingRows s 31 32 33 34 crossingTape = true ∧
      Nonempty (SourceHead s root decl) ∧
      WindowMeaning window fitModel ∧ fitModel.nativeSyntax asked.center = none :=
  ⟨by decide +kernel,by decide +kernel,⟨originalSourceHead⟩,
    mode_window_sound window fitModel current_three_level_sample_has_a_fitting_model_and_no_native_center.1,
    current_three_level_sample_has_a_fitting_model_and_no_native_center.2⟩

theorem misplaced_source_positions_do_not_authenticate_this_window :
    acceptsEndpoints s root decl {endpointTape with lowerOrdinal := 1, upperOrdinal := 0} = false ∧
    acceptsEndpoints s root decl {endpointTape with upperOrdinal := 0} = false ∧
    acceptsEndpoints s root decl {endpointTape with argumentOrdinal := 1} = false ∧
    acceptsEndpoints s root decl {endpointTape with declarationId := 991} = false ∧
    acceptsEndpoints wrongIssuer root decl endpointTape = false ∧
    acceptsEndpoints sameOuterSlot root decl endpointTape = false := by decide +kernel

theorem rejected_crossing_certificate_is_not_a_negative_model :
    checkCrossingRows s 31 32 33 34 {crossingTape with ad := 14} = false ∧
    checkCrossingRows s 31 32 33 34 {crossingTape with cb := 14} = false ∧
    checkCrossingRows s 31 32 33 34 {crossingTape with ad := 2,cb := 1} = false ∧
    Fits s fitModel :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    current_three_level_sample_has_a_fitting_model_and_no_native_center.1⟩

end Yulang.G20OriginalEnd534.ActualThree
