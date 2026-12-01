import Yulang.GeneralDeclarativeI65I74G08PlainMergeSyntax517

set_option maxHeartbeats 19000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (Origin)
open PlainMerged416 (variantRow416 originX6)
open CommonNominalFullCarrier (Equivalent)
open GeneralDeclarativeEntailment320 (Holds)

structure WholeTagRowWire517 where
  argument : Nat
  origin : Nat
  lower : Nat
  center : Nat
  upper : Nat
  writtenJoin : Nat

structure PhysicalTaggedWhole517 (s : I72.State) (q : I72.Request) (w : WholeTagRowWire517)
    (tag : Nat) where
  arg : Capture
  payload : Capture
  atArgument : q.demand.arguments[w.argument]? = some arg
  source : Origin
  atOrigin : s.core.origins[w.origin]? = some source
  centerOfArgument : source.slot = arg.center
  originEndpoint : source.endpoint = originX6 tag payload.center
  lowerRow : s.core.current.ordinary.equations[w.lower]? =
    some (variantRow416 arg.lower tag payload.lower)
  centerRow : s.core.current.ordinary.equations[w.center]? =
    some (variantRow416 arg.center tag payload.center)
  upperRow : s.core.current.ordinary.equations[w.upper]? =
    some (variantRow416 arg.upper tag payload.upper)
  first : Expr
  second : Expr
  actualMerge : s.core.current.ordinary.equations[w.writtenJoin]? =
    some ⟨payload.center,.join first second⟩

/-- The packet never supplies a payload coordinate or an arm value.
Those are obtained by reading the equations at the requested source slots. -/
def inspectTagPayload517 (row : Equation) (root tag : Nat) :
    Option { payload : Nat // row = variantRow416 root tag payload } :=
  match h : row.right with
  | .variant t (.variable payload) =>
    if same : row.left = root ∧ t = tag then
      some ⟨payload,by cases row; simp_all [variantRow416]⟩
    else none
  | _ => none

def readActualTagPayloadRow517 (rows : List Equation) (i root tag : Nat) :
    Option { payload : Nat // rows[i]? = some (variantRow416 root tag payload) } :=
  if has : rows[i]?.isSome then
    (inspectTagPayload517 (rows[i]?.get has) root tag).map fun got =>
      ⟨got.val,(Option.some_get has).symm.trans (congrArg some got.property)⟩
  else none

theorem actual_tag_payload_row_read_is_the_physically_written_row517
    (rows : List Equation) (i root tag payload : Nat) :
    (readActualTagPayloadRow517 rows i root tag).map Subtype.val = some payload ↔
      rows[i]? = some (variantRow416 root tag payload) := by
  constructor
  · intro seen
    obtain ⟨x,_,same⟩ := Option.map_eq_some_iff.mp seen
    subst payload
    exact x.2
  · intro h
    have someRow : rows[i]?.isSome = true := by simp [h]
    have same := Option.some.inj ((Option.some_get someRow).trans h)
    have okay : (inspectTagPayload517 (rows[i]?.get someRow) root tag).isSome = true := by
      rw [same]
      simp [inspectTagPayload517,variantRow416]
    obtain ⟨found,eq⟩ := Option.isSome_iff_exists.mp okay
    have vals : found.val = payload := by
      have rhs := congrArg Equation.right (found.property.symm.trans same)
      simpa [variantRow416] using rhs
    simp [readActualTagPayloadRow517,someRow,eq,vals]


def originalListCell517 {α : Type} (rows : List α) (i : Nat) :
    Option {x : α // rows[i]? = some x} :=
  if has : rows[i]?.isSome then some ⟨(rows[i]?).get has,(Option.some_get has).symm⟩ else none

theorem original_list_cell_reifies_its_exact_position517
    {α : Type} (rows : List α) (i : Nat) (x : α) (h : rows[i]? = some x) :
    originalListCell517 rows i = some ⟨x,h⟩ := by
  have found : rows[i]?.isSome = true := by simp [h]
  rw [originalListCell517,dite_eq_left found]
  apply congrArg some
  apply Subtype.ext
  exact Option.some.inj ((Option.some_get found).trans h)

def originalOrdinaryTagEq517 (e : CommonRecursiveNominalIntervals.Endpoint Nat) (tag payload : Nat) : Bool :=
  match e with
  | .ordinary (.variant t (.var x)) => t == tag && x == payload
  | _ => false

theorem original_ordinary_tag_exact517 (e : CommonRecursiveNominalIntervals.Endpoint Nat)
    (t x : Nat) :
    originalOrdinaryTagEq517 e t x = true ↔ e = originX6 t x := by
  constructor
  · intro yes
    unfold originalOrdinaryTagEq517 at yes
    split at yes
    · rename_i _ tag payload
      have two := Bool.and_eq_true_iff.mp yes
      have tagEq : tag = t := beq_iff_eq.mp two.1
      have valEq : payload = x := beq_iff_eq.mp two.2
      subst tag payload
      rfl
    · contradiction
  · rintro rfl
    simp [originalOrdinaryTagEq517,originX6]

def readPhysicalTaggedWhole517 (s : I72.State) (q : I72.Request) (w : WholeTagRowWire517)
    (tag : Nat) : Option (PhysicalTaggedWhole517 s q w tag) := do
  let rows := s.core.current.ordinary.equations
  let ⟨arg,atArg⟩ ← originalListCell517 q.demand.arguments w.argument
  let lo ← readActualTagPayloadRow517 rows w.lower arg.lower tag
  let mid ← readActualTagPayloadRow517 rows w.center arg.center tag
  let hi ← readActualTagPayloadRow517 rows w.upper arg.upper tag
  let ⟨source,authored⟩ ← originalListCell517 s.core.origins w.origin
  if linked : source.slot = arg.center ∧ originalOrdinaryTagEq517 source.endpoint tag mid.val = true then
    let ⟨row,literal⟩ ← originalListCell517 rows w.writtenJoin
    match rhs : row.right with
    | .join a b =>
      if target : row.left = mid.val then
        some ⟨arg,⟨lo.val,mid.val,hi.val⟩,atArg,source,authored,linked.1,
          (original_ordinary_tag_exact517 ..).mp linked.2,lo.2,mid.2,hi.2,a,b,
          literal.trans (congrArg some (by cases row; simp_all))⟩
      else none
    | _ => none
  else none

theorem exact_tag_payload_row_read_keeps_its_physical_certificate517
    (rows : List Equation) (i root tag payload : Nat)
    (actual : rows[i]? = some (variantRow416 root tag payload)) :
    readActualTagPayloadRow517 rows i root tag = some ⟨payload,actual⟩ := by
  obtain ⟨v,found,same⟩ := Option.map_eq_some_iff.mp
    ((actual_tag_payload_row_read_is_the_physically_written_row517 rows i root tag payload).mpr actual)
  exact found.trans (congrArg some (Subtype.ext same))

theorem replay_reads_back_the_entire_independent_literal_merge_site517
    {s q w tag} (a : PhysicalTaggedWhole517 s q w tag) :
    readPhysicalTaggedWhole517 s q w tag = some a := by
  rcases a with ⟨arg,⟨lo,mid,hi⟩,atArg,source,atSource,slot,endpoint,lower,center,upper,l,r,theJoin⟩
  have endpointOK := (original_ordinary_tag_exact517 source.endpoint tag mid).mpr endpoint
  simp [readPhysicalTaggedWhole517,
    original_list_cell_reifies_its_exact_position517 _ _ _ atArg,
    exact_tag_payload_row_read_keeps_its_physical_certificate517 _ _ _ _ _ lower,
    exact_tag_payload_row_read_keeps_its_physical_certificate517 _ _ _ _ _ center,
    exact_tag_payload_row_read_keeps_its_physical_certificate517 _ _ _ _ _ upper,
    original_list_cell_reifies_its_exact_position517 _ _ _ atSource,
    original_list_cell_reifies_its_exact_position517 _ _ _ theJoin,slot,endpointOK]


theorem every_model_of_the_same_source_sees_all_three_tag_rows_and_the_actual_whole_join517
    {s q w tag} (a : PhysicalTaggedWhole517 s q w tag) (m : I72.Model) (fit : Fits s m) :
    Holds m.assignment (variantRow416 a.arg.lower tag a.payload.lower) ∧
    Holds m.assignment (variantRow416 a.arg.center tag a.payload.center) ∧
    Holds m.assignment (variantRow416 a.arg.upper tag a.payload.upper) ∧
    Equivalent (m.assignment a.payload.center).1
      ( .union
        (value (GeneralDeclarativeHead320.environment m.assignment) .actual a.first)
        (value (GeneralDeclarativeHead320.environment m.assignment) .actual a.second)) := by
  refine ⟨fit.1.1.2 _ (List.mem_of_getElem? a.lowerRow),
    fit.1.1.2 _ (List.mem_of_getElem? a.centerRow),
    fit.1.1.2 _ (List.mem_of_getElem? a.upperRow),?_⟩
  exact fit.1.1.2 _ (List.mem_of_getElem? a.actualMerge)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
