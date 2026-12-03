import Yulang.GeneralDeclarativeI65I74SurfaceA2I116594
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Prefix598
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Compose599
import Yulang.GeneralDeclarativeI65I74SurfaceA2Actual594

/-! The S2 ordinal table does not supply a physical owner; ownership,
spans, and all addresses still come from the original lexical receipt. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

def isImplRow615 (r : Located Stmt) : Bool :=
  match r.value with | .impl _ => true | _ => false

def prefixRanksFrom (rank : Nat) : List (Located Stmt) → List Nat
  | [] => [rank]
  | row::rows => rank :: prefixRanksFrom (rank + if isImplRow615 row then 1 else 0) rows

theorem prefix_ranks_include_the_end (rows : List (Located Stmt)) (rank : Nat) :
    (prefixRanksFrom rank rows).length = rows.length+1 := by
  induction rows generalizing rank with
  | nil => rfl
  | cons h t ih => simp [prefixRanksFrom,ih]

theorem prefix_rank_at_any_in_bounds_statement_is_its_exact_original_count
    (rows : List (Located Stmt)) (rank i : Nat) (h : i ≤ rows.length) :
    (prefixRanksFrom rank rows)[i]? = some (rank + ((rows.take i).filter isImplRow615).length) := by
  induction rows generalizing rank i with
  | nil =>
    have eq : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    simp [prefixRanksFrom]
  | cons row rs ih =>
    cases i with
    | zero => simp [prefixRanksFrom]
    | succ j =>
      have hj : j ≤ rs.length := Nat.le_of_succ_le_succ h
      simp only [prefixRanksFrom,List.getElem?_cons_succ,ih _ _ hj,List.take_succ_cons,List.filter_cons]
      cases isImplRow615 row <;> simp [Nat.add_assoc,Nat.add_comm]

def originalOrdinalTable (f : File) : Array Nat :=
  (prefixRanksFrom 0 f.rows).toArray

def indexedOriginalPrefixRank (f : File) (i : Nat) : Option Nat :=
  (originalOrdinalTable f)[min i f.rows.length]?

theorem safely_indexed_table_agrees_with_original_prefix_count_even_past_end
    (f : File) (i : Nat) : indexedOriginalPrefixRank f i = some (I116.priorImplCount f i) := by
  unfold indexedOriginalPrefixRank originalOrdinalTable
  rw [List.getElem?_toArray,prefix_rank_at_any_in_bounds_statement_is_its_exact_original_count _ _ _
    (Nat.min_le_right _ _)]
  unfold I116.priorImplCount
  by_cases h : i ≤ f.rows.length
  · simp [Nat.min_eq_left h] <;> rfl
  · simp [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)),
      List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge h))] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597
open SurfaceA1Goal570 (Span Located receiverType itemType returned rhsType)

/-- Compute the exact reservation, using the table solely for the
ordinal. Physical ownership is still the checked lexical input. -/
def reservationWithOrdinalTable (f : File) (ranks : Array Nat)
    (kid : Mark × Span) : Option Reservation := do
  let k ← outputKindFor kid.1.site
  let n ← ranks[min kid.1.owner f.rows.length]?
  return ⟨kid.1.owner,n,k,slotId f.rows.length kid.1.owner k,kid.1,kid.2⟩

theorem the_cached_prefix_rank_keeps_every_reservation_field_including_false_sites
    (f : File) (kid : Mark × Span) :
    reservationWithOrdinalTable f (originalOrdinalTable f) kid = reservationOf f kid := by
  unfold reservationWithOrdinalTable reservationOf
  have hit := safely_indexed_table_agrees_with_original_prefix_count_even_past_end f kid.1.owner
  change (originalOrdinalTable f)[min kid.1.owner f.rows.length]? =
    some (I116.priorImplCount f kid.1.owner) at hit
  simp only [hit,Bind.bind,Option.bind_some] <;> rfl

def makePrefixWithRanks615 (p : LexicalTransfer) (ranks : Array Nat)
    (q : Nat) (s : Located Stmt) (c : Call) : Prefix :=
  let source := p.file.rows.zipIdx
  let recs := source.filterMap recursiveAt
  let rows := .root q (c.span s.span) ::
    (source.filterMap (writtenItem q c.operand) ++ recs.map fun (i,r) => .recursiveRhs i r)
  let edges := (recs.map fun (i,_) => (rhsType i,returned i)) ++
    recs.flatMap (transferEdges q c.operand)
  ⟨q,rows,edges,List.range rows.length,List.range edges.length,[],
    p.children.filterMap (reservationWithOrdinalTable p.file ranks)⟩

def makePrefixFromOneOrdinalTable (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) : Prefix :=
  makePrefixWithRanks615 p (originalOrdinalTable p.file) q s c

theorem one_ordinal_table_keeps_all_rows_edges_addresses_and_ordered_reservations
    (p : LexicalTransfer) (q : Nat) (s : Located Stmt) (c : Call) :
    makePrefixFromOneOrdinalTable p q s c = makePrefix p q s c := by
  have same : reservationWithOrdinalTable p.file (originalOrdinalTable p.file) = reservationOf p.file :=
    funext (the_cached_prefix_rank_keeps_every_reservation_field_including_false_sites p.file)
  simp only [makePrefixFromOneOrdinalTable,makePrefixWithRanks615,makePrefix,same]

def lowerOriginalWithRankedPrefix (b : ByteArray) (q : Nat) : Option Prefix := do
  let p ← recoverLexicalTransfer b
  let s ← p.file.rows[q]?
  let .call c := s.value | none
  return makePrefixFromOneOrdinalTable p q s c

theorem the_shared_s2_ordinal_table_is_exact_for_every_original_file_and_call
    (b : ByteArray) (q : Nat) :
    lowerOriginalWithRankedPrefix b q = lowerOriginal b q := by
  simp only [lowerOriginalWithRankedPrefix,lowerOriginal,
    one_ordinal_table_keeps_all_rows_edges_addresses_and_ordered_reservations] <;> rfl

def checkRankedPrefix615 (b : ByteArray) (q : Nat) (candidate : Prefix) : Bool :=
  match lowerOriginalWithRankedPrefix b q with
  | none => false
  | some p => decide (p = candidate)

theorem the_ranked_s2_checker_accepts_exactly_the_same_candidate_prefixes
    (b : ByteArray) (q : Nat) (candidate : Prefix) :
    checkRankedPrefix615 b q candidate = checkPrefix b q candidate := by
  simp only [checkRankedPrefix615,checkPrefix,
    the_shared_s2_ordinal_table_is_exact_for_every_original_file_and_call] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2


namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem original_ranked_prefix_has_both_authored_kinds_at_one_real_owner :
    ∃ p, lowerOriginalWithRankedPrefix positive.text.toByteArray 11 = some p ∧
      ExactPrefix positive 11 seedCall p ∧
      ((p.reservations.filter (fun r => r.source == 7)).map
        (fun r => (r.kind,r.implOrdinal,r.id))) =
          [(.whereResult,2,63),(.implResult,2,62)] := by
  have auth := authored_scope_has_exact_range positive_actual_canonical_grammar
  obtain ⟨p,old,exact⟩ := unchanged_scoped_s2_ordinary_source_lowering_holds
    positive.text.toByteArray positive 11 seedCall auth positive_call_at_11
  refine ⟨p,(the_shared_s2_ordinal_table_is_exact_for_every_original_file_and_call ..).trans old,exact,?_⟩
  rw [exact.2.2.2.2.2.2.2.2.1]
  decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

