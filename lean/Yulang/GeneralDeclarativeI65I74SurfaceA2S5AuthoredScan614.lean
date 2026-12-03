import Yulang.GeneralDeclarativeI65I74SurfaceA2I116594

/-! One pass through original statements. Its ordered entries are
exactly those of the independent physical-position reference, which
is kept unchanged. Ordinals count all implementations, not just those
affecting the current role or named output. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

private def isImpl (r : Located Stmt) : Bool :=
  match r.value with
  | .impl _ => true
  | _ => false

def scanAuthoredFrom (row ordinal : Nat) : List (Located Stmt) → List Entry
  | [] => []
  | r :: rs =>
    match r.value with
    | .impl d => ⟨ordinal,row,r.span,d⟩ :: scanAuthoredFrom (row+1) (ordinal+1) rs
    | _ => scanAuthoredFrom (row+1) ordinal rs

private def positionReference (rs : List (Located Stmt)) (row ordinal j : Nat) : Option Entry := do
  let r ← rs[j]?
  let .impl d := r.value | none
  return ⟨ordinal + ((rs.take j).filter isImpl).length,row+j,r.span,d⟩

private theorem scanner_matches_position_reference
    (rs : List (Located Stmt)) (row ordinal : Nat) :
    scanAuthoredFrom row ordinal rs =
      (List.range rs.length).filterMap (positionReference rs row ordinal) := by
  induction rs generalizing row ordinal with
  | nil => rfl
  | cons r rs ih =>
    have tail :
        (fun j => positionReference (r :: rs) row ordinal (Nat.succ j)) =
        positionReference rs (row+1) (ordinal + if isImpl r then 1 else 0) := by
      funext j
      unfold positionReference
      simp only [List.getElem?_cons_succ,List.take_succ_cons,List.filter_cons]
      cases isImpl r <;>
        simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.succ_eq_add_one] <;> rfl
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    rw [Function.comp_def,tail]
    cases v : r.value <;>
      simp [scanAuthoredFrom,positionReference,isImpl,v,ih] <;> rfl

/-- A tail-recursive authored scan: only the accumulated implementation
list is reversed at the end. No earlier prefix is scanned again. -/
def scanAuthoredAcc (row ordinal : Nat) (acc : List Entry) :
    List (Located Stmt) → List Entry
  | [] => acc.reverse
  | r :: rs =>
    match r.value with
    | .impl d => scanAuthoredAcc (row+1) (ordinal+1) (⟨ordinal,row,r.span,d⟩ :: acc) rs
    | _ => scanAuthoredAcc (row+1) ordinal acc rs

theorem tail_scan_replays_the_same_entries_after_any_original_prefix
    (rs : List (Located Stmt)) (row ordinal : Nat) (acc : List Entry) :
    scanAuthoredAcc row ordinal acc rs = acc.reverse ++ scanAuthoredFrom row ordinal rs := by
  induction rs generalizing row ordinal acc with
  | nil => simp [scanAuthoredAcc,scanAuthoredFrom]
  | cons r rs ih =>
    cases tag : r.value <;>
      simp [scanAuthoredAcc,scanAuthoredFrom,tag,ih,List.reverse_cons,List.append_assoc]

def scanAuthored (f : File) : List Entry :=
  scanAuthoredAcc 0 0 [] f.rows

/-- Exact equality of full lists, not just set equality or matching keys. -/
theorem authored_scan_preserves_all_original_rows_ordinals_and_spans (f : File) :
    scanAuthored f = I116.authoredEntries f := by
  simp only [scanAuthored,tail_scan_replays_the_same_entries_after_any_original_prefix,
    List.reverse_nil,List.nil_append,scanner_matches_position_reference,I116.authoredEntries,I116.positions]
  congr 1
  funext i
  simp [positionReference,I116.authoredEntryAt,I116.priorImplCount] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RootReuse614
