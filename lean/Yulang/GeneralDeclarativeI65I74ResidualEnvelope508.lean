import Yulang.GeneralDeclarativeI65I74ResidualValuesWire508
import Yulang.GeneralDeclarativeI65I74OriginalWhereReport496

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OpenTail414 (checkRawDemandCycle496 check_raw_K2_is_original_RootCycle496)

def physicalCode508 : SourceRowRef508 → Nat × Nat × Nat
  | .authored i => (0,i,0)
  | .produced i owner => (1,i,owner)

def readPhysical508 : Nat → Nat → Nat → Option SourceRowRef508
  | 0,i,0 => some (.authored i)
  | 1,i,owner => some (.produced i owner)
  | _,_,_ => none

def encodePath508 : EndpointPath508 → List Nat
  | .endHere row n =>
    let (tag,i,o) := physicalCode508 row
    [0,tag,i,o,n]
  | .nextRows row n tail =>
    let (tag,i,o) := physicalCode508 row
    1::tag::i::o::n::encodePath508 tail

def decodePath508 : List Nat → Option EndpointPath508
  | [0,tag,i,o,n] => (readPhysical508 tag i o).map (.endHere · n)
  | 1::tag::i::o::n::tail => do
    let row ← readPhysical508 tag i o
    let further ← decodePath508 tail
    pure (.nextRows row n further)
  | _ => none

theorem replay_roundtrips_every_actual_endpoint_path508 (path : EndpointPath508) :
    decodePath508 (encodePath508 path) = some path := by
  induction path with
  | endHere row len => cases row <;> rfl
  | nextRows row len tail ih =>
    cases row <;> simp [encodePath508,physicalCode508,decodePath508,readPhysical508,ih]

def encodeValuePaths508 (key : G07ValueKey508) (v : ValuePaths508) : G07Wire508 :=
  let low := encodePath508 v.lo
  ⟨[key.index,key.argument,low.length],low ++ encodePath508 v.hi,[]⟩

def decodeValuePaths508 (key : G07ValueKey508) (w : G07Wire508) : Option ValuePaths508 := do
  let [i,j,n] := w.locators | none
  if i ≠ key.index ∨ j ≠ key.argument ∨ w.orderedTree ≠ [] then none else do
    let lo ← decodePath508 (w.sourceRows.take n)
    let hi ← decodePath508 (w.sourceRows.drop n)
    pure ⟨lo,hi⟩

theorem value_paths_roundtrip_with_the_original_locator508 (key : G07ValueKey508) (v : ValuePaths508) :
    decodeValuePaths508 key (encodeValuePaths508 key v) = some v := by
  cases v
  simp [decodeValuePaths508,encodeValuePaths508,replay_roundtrips_every_actual_endpoint_path508]

def rawRootBit508 (p : FullProblem) : Bool :=
  checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand

/-- A scoped envelope for the raw and value lanes. It is not the G07
selected producer and is not installed as a new resolver. -/
def checkResidualScope508 {p : FullProblem} (s : SourceLedger502 p) :
    Sum Flat481.FlatReport G07Report508 → Sum Flat481.FlatWitness G07Wire508 → Bool
  | .inl r,.inl w => Flat481.check_full_flat p r w
  | .inr .rawRoot,.inr w =>
    rawRootBit508 p && decide (w.locators = [] ∧ w.sourceRows = [] ∧ w.orderedTree = [])
  | .inr (.values key lo hi),.inr w =>
    if rawRootBit508 p then false else
      match decodeValuePaths508 key w with
      | none => false
      | some paths => checkValueReport508 s key lo hi paths
  | _,_ => false

theorem residual_scope_preserves_the_old_flat_and_crossing_behavior508
    {p : FullProblem} (s : SourceLedger502 p) :
    (∀ r w, checkResidualScope508 s (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
    (∀ r g w v, checkResidualScope508 s (.inl r) (.inr v) = false ∧
      checkResidualScope508 s (.inr g) (.inl w) = false) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro r g w v
  cases g <;> exact ⟨rfl,rfl⟩

theorem residual_scope_raw_iff_original_root_cycle508 {p : FullProblem}
    (s : SourceLedger502 p) :
    (∃ w, checkResidualScope508 s (.inr .rawRoot) (.inr w) = true) ↔
      RootCycle p.old.state p.old.root := by
  constructor
  · rintro ⟨w,h⟩
    exact (check_raw_K2_is_original_RootCycle496 p).mp ((Bool.and_eq_true_iff.mp h).1)
  · intro h
    exact ⟨⟨[],[],[]⟩,by simp [checkResidualScope508,
      show rawRootBit508 p = true from (check_raw_K2_is_original_RootCycle496 p).mpr h]⟩

theorem raw_priority_blocks_each_new_nonroot_report508 {p : FullProblem}
    (s : SourceLedger502 p) (r : G07Report508) (w : G07Wire508)
    (cycle : RootCycle p.old.state p.old.root) (other : r ≠ .rawRoot) :
    checkResidualScope508 s (.inr r) (.inr w) = false := by
  cases r with
  | rawRoot => exact False.elim (other rfl)
  | values k l h =>
    simp [checkResidualScope508,show rawRootBit508 p = true from
      (check_raw_K2_is_original_RootCycle496 p).mpr cycle]
  | selected => rfl

theorem residual_value_envelope_iff_original_receipt508 {p : FullProblem}
    (s : SourceLedger502 p) (k : G07ValueKey508) (l h : EndpointShape508) :
    (∃ w, checkResidualScope508 s (.inr (.values k l h)) (.inr w) = true) ↔
      ExactResidualReport508 p s (.values k l h) := by
  constructor
  · rintro ⟨w,run⟩
    cases raw : rawRootBit508 p with
    | true => simp [checkResidualScope508,raw] at run
    | false =>
      cases got : decodeValuePaths508 k w with
      | none => simp [checkResidualScope508,raw,got] at run
      | some v =>
        exact ⟨fun cycle => by
          have yes := (check_raw_K2_is_original_RootCycle496 p).mpr cycle
          exact Bool.noConfusion (raw.symm.trans yes),
          (complete_value_receipts_are_exactly_backed_record_subtractions508 ..).mp
            ⟨v,by simpa [checkResidualScope508,raw,got] using run⟩⟩
  · intro good
    obtain ⟨v,run⟩ := (complete_value_receipts_are_exactly_backed_record_subtractions508 ..).mpr good.2
    have raw : rawRootBit508 p = false := Bool.eq_false_iff.mpr
      fun b => good.1 ((check_raw_K2_is_original_RootCycle496 p).mp b)
    exact ⟨encodeValuePaths508 k v, by simp [checkResidualScope508,raw,
      value_paths_roundtrip_with_the_original_locator508,run]⟩

theorem residual_value_envelope_has_the_same_meaning_in_all_full_fits508
    {p : FullProblem} (s : SourceLedger502 p) (k : G07ValueKey508) (l h : EndpointShape508)
    (w : G07Wire508) (yes : checkResidualScope508 s (.inr (.values k l h)) (.inr w) = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ExactResidualEvidence508 p s m (.values k l h) := by
  obtain ⟨_,a,eq,inp⟩ := (residual_value_envelope_iff_original_receipt508 s k l h).mp ⟨w,yes⟩
  exact ⟨a,eq,inp,exact_residual_value_and_interval_do_not_invent_a_center_row508 inp m fit.1⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
