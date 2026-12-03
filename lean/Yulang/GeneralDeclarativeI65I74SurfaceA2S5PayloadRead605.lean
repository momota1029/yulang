import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectComplete605

/-! A narrow structural decoder for the next stage, separate from S5b
and K2. It translates the selected template's field payload only;
it never chooses a candidate, tests expected output or closes a cycle. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S4 S5
open SurfaceA1Goal570 (itemType returned labelKey)
open CommonNominalFullCarrier (Ty)

structure Step where
  recOwner : Nat
  label : Nat
  sourceEntry : Nat
  sourcePort : Nat
  targetEntry : Nat
  targetPort : Nat
  deriving DecidableEq, Repr

/-- Re-read the matching physical entry and decode a local field
reference. An ambient type, out-of-range entry, or mismatched label or
source port cannot provide the decoded step. The union path is merely
how the enclosing solver template stores the written field. This local
function alone does not authenticate a caller-supplied layout. -/
def readAt (layout : FieldLayout) (l : Nat) (p : Ty)
    (seen : OuterRead) (path : List SumSide) : Option Step := do
  let .recordRoot i observed entry sourcePort := seen | none
  let actualOwner := match layout with | .unaliased j | .aliased j _ => j
  if i != actualOwner || entry != layout.entry || observed != l then none else
  let actualPort ← layout.ports[entry]?
  if actualPort != sourcePort then none else
  let base ← (layout.body l p)[entry]?
  let .record field (.inl target) .emptyRecord ← readPaddingPath base path | none
  if field != l then none else
  let dest ← layout.ports[target]?
  return ⟨i,field,entry,sourcePort,target,dest⟩

/-- On the already-identified actual recursive item there is one
physical destination despite the two padded syntactic paths. -/
theorem both_padded_copies_decode_the_same_physical_payload
    (i q l : Nat) (p : Ty) :
    let seen := OuterRead.recordRoot i l 2 (itemType q)
    let layout := FieldLayout.aliased i q
    let step : Step := ⟨i,l,2,itemType q,0,returned i⟩
    readAt layout l p seen [.left,.left] = some step ∧
    readAt layout l p seen [.left,.right,.left] = some step ∧
    step.sourcePort ≠ step.targetPort := by
  refine ⟨?_,?_,?_⟩
  · simp [readAt,FieldLayout.entry,FieldLayout.ports,FieldLayout.body,Kernel.threeBody,
      Kernel.threeRetLayer,readPaddingPath]
  · simp [readAt,FieldLayout.entry,FieldLayout.ports,FieldLayout.body,Kernel.threeBody,
      Kernel.threeRetLayer,readPaddingPath]
  · simp [itemType,returned] <;> omega


/-- The structural decoder can be applied to the exact prepared item,
not to a copy selected by packed-type equality. No K2 judgment follows. -/
theorem exact_recursive_outer_determines_its_written_payload_coordinates
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {i l entry port : Nat}
    (prep : ExactPreparation b f q c p)
    (observed : ExactOuter f q c p (.recordRoot i l entry port)) :
    ∃ r arg, OriginRec f i r ∧ c.operand = .recCall r.name arg ∧
      l = labelKey r.field ∧
      readAt (layoutFor p.scheme i) l (S4.bottomParams (returned i)).1
        (.recordRoot i l entry port) [.left,.left] =
        some ⟨i,l,entry,port,0,returned i⟩ ∧ port ≠ returned i := by
  obtain ⟨r,arg,item,origin,_,operand,label,entryAt,_,portAt,_⟩ := observed
  have layout : layoutFor p.scheme i = .aliased i q := by
    simp [layoutFor,S4.activeAt,item,prep.scheme.prefixExact.1]
  subst port
  have entryTwo : entry = 2 := entryAt
  subst entry
  obtain ⟨one,_,distinct⟩ :=
    both_padded_copies_decode_the_same_physical_payload i q l (S4.bottomParams (returned i)).1
  exact ⟨r,arg,origin,operand,label,layout.symm ▸ one,distinct⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
