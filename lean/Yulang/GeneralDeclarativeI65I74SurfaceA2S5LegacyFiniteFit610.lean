import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalBoundary610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Rows598

/-! A finite evaluator for the old evidence predicate's weaker output
address condition. These are not language semantics or a substitute
for actual authored output reservations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
open SurfaceA2Goal594 S1 S1.File596 S4 S5 PostOutput Packet609
open SurfaceA1Goal570 (key receiverType itemType returned rhsType)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent nominal)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open InputCoordinates475 (rawAt)
open GeneralDeclarativeHead320 (Models Equation)

def originalBlockedSlots (f : File) (q : Nat) : List Nat :=
  receiverType q :: itemType q :: (f.rows.zipIdx.filterMap S2.recursiveAt).flatMap
    (fun (i,_) => [returned i,rhsType i])

theorem not_in_original_blocked_slots_iff_legacy_fresh
    {f : File} {q z : Nat} : z ∉ originalBlockedSlots f q ↔ notOldInputSlot f q z := by
  constructor
  · intro miss
    refine ⟨fun e => miss (by simp [originalBlockedSlots,e]),
      fun e => miss (by simp [originalBlockedSlots,e]),?_⟩
    intro i r actual
    have h := S2.recursive_scan_has_exact_written_origin.mpr actual
    constructor <;> intro e <;> apply miss <;>
      simp only [originalBlockedSlots,List.mem_cons] <;> right <;> right <;>
      apply List.mem_flatMap.mpr <;> exact ⟨(i,r),h,by simp [e]⟩
  · rintro ⟨a,b,rec⟩ mem
    simp only [originalBlockedSlots,List.mem_cons] at mem
    rcases mem with e | e | h
    · exact a e
    · exact b e
    · obtain ⟨⟨i,r⟩,h,when⟩ := List.mem_flatMap.mp h
      have safe := rec i r (S2.recursive_scan_has_exact_written_origin.mp h)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at when
      exact when.elim safe.1 safe.2

def literalBinding (f : File) (row : Nat × WrittenOutput) : Option (Nat × Nat) :=
  (enumAtName f row.2.chosenValue).map fun i => (row.1,key i)

theorem decoded_literal_bindings_preserve_exact_order_and_encode
    {f : File} {rows : List (Nat × WrittenOutput)} {bindings : List (Nat × Nat)}
    (h : rows.mapM (literalBinding f) = some bindings) :
    bindings.map Prod.fst = rows.map Prod.fst ∧
    rows.mapM (encodedWrite f) = some (bindings.map (fun (z,i) => literalRow z i)) := by
  induction rows generalizing bindings with
  | nil =>
    have same : [] = bindings := by simpa using h
    subst bindings
    exact ⟨rfl,rfl⟩
  | cons row rest ih =>
    obtain ⟨z,out⟩ := row
    cases tag : enumAtName f out.chosenValue with
    | none => simp [List.mapM_cons,literalBinding,tag] at h
    | some i =>
      cases remain : rest.mapM (literalBinding f) with
      | none => simp [List.mapM_cons,literalBinding,tag,remain] at h
      | some pairs =>
        have same : (z,key i) :: pairs = bindings := by
          simpa [List.mapM_cons,literalBinding,tag,remain] using h
        subst bindings
        obtain ⟨whereId,produced⟩ := ih remain
        simp [whereId,List.mapM_cons,encodedWrite,tag,produced,literalRow]

theorem any_encoded_write_list_can_be_read_as_ordered_literal_bindings
    {f : File} {rows : List (Nat × WrittenOutput)} {eqs : List Equation}
    (enc : rows.mapM (encodedWrite f) = some eqs) :
    (rows.mapM (literalBinding f)).isSome = true := by
  induction rows generalizing eqs with
  | nil => rfl
  | cons row rest ih =>
    cases tag : enumAtName f row.2.chosenValue with
    | none => simp [List.mapM_cons,encodedWrite,tag] at enc
    | some i =>
      cases remain : rest.mapM (encodedWrite f) with
      | none => simp [List.mapM_cons,encodedWrite,tag,remain] at enc
      | some tail =>
        obtain ⟨actual,h⟩ := Option.isSome_iff_exists.mp (ih remain)
        simp [List.mapM_cons,literalBinding,tag,h]

theorem every_distinct_fresh_literal_binding_list_fits_the_original_graph
    {f : File} {q : Nat} {c : Call} {s : Scheme} {m : Assignment}
    (pre : S2.ExactPrefix f q c s.originalPrefix) (base : Models (raw s) m)
    (writes : List (Nat × Nat)) (diff : (writes.map Prod.fst).Nodup)
    (fresh : ∀ row ∈ writes, notOldInputSlot f q row.1) :
    ∃ mm : Assignment, Models
      {raw s with equations := (raw s).equations ++ writes.map (fun (z,k) => literalRow z k)} mm := by
  induction writes with
  | nil => exact ⟨m,by simpa using base⟩
  | cons hd tl ih =>
    obtain ⟨z,k⟩ := hd
    simp only [List.map_cons,List.nodup_cons] at diff
    obtain ⟨mm,tail⟩ := ih diff.2 (fun x hx => fresh x (List.mem_cons_of_mem _ hx))
    have base' : Models (raw s) mm :=
      ⟨tail.1,fun e he => tail.2 e (List.mem_append_left _ he)⟩
    have add := literal_overwrite_models_the_actual_appended_graph pre base'
      (fresh _ List.mem_cons_self) (ctor := k)
    let written := overwriteLiteral mm z k
    refine ⟨written,add.1,?_⟩
    intro e mem
    change e ∈ (raw s).equations ++ (literalRow z k :: tl.map (fun (y,t) => literalRow y t)) at mem
    rcases List.mem_append.mp mem with old | output
    · exact add.2 e (List.mem_append_left _ old)
    · rcases List.mem_cons.mp output with first | later
      · subst e
        exact add.2 _ (List.mem_append_right _ (by simp))
      · obtain ⟨⟨y,t⟩,inTail,rfl⟩ := List.mem_map.mp later
        have notEq : y ≠ z := by
          intro h
          subst y
          exact diff.1 (List.mem_map.mpr ⟨(z,t),inTail,rfl⟩)
        have keep := (literal_overwrite_keeps_every_other_input_and_all_rows mm z k y notEq).1
        have originally := tail.2 (literalRow y t) (List.mem_append_right _ later)
        change Equivalent (written y).1 (nominal t [])
        rw [show written y = mm y from keep]
        exact originally

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Legacy
