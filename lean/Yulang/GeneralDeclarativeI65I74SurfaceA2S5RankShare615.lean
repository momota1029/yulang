import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ranked615
import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Goal601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5AuthoredScan614

/-! Fuse the already proved entry scan with the S2 ordinal table. The
same original located row produces both views; a table fill does not
change the original decoder, owner, reservation kind, or address. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597
open RootReuse614
open SurfaceA1Goal570 (Located)

def scanBothAcc615 (row rank : Nat) (entries : List Entry) (ranks : List Nat) :
    List (Located Stmt) → List Entry × List Nat
  | [] => (entries.reverse,(rank :: ranks).reverse)
  | r :: rs =>
    match r.value with
    | .impl d => scanBothAcc615 (row+1) (rank+1) (⟨rank,row,r.span,d⟩ :: entries) (rank :: ranks) rs
    | _ => scanBothAcc615 (row+1) rank entries (rank :: ranks) rs

theorem fused_walk_exactly_reproduces_both_original_projections_after_every_prefix
    (rs : List (Located Stmt)) (row rank : Nat) (entries : List Entry) (ranks : List Nat) :
    scanBothAcc615 row rank entries ranks rs =
      (entries.reverse ++ scanAuthoredFrom row rank rs,
        ranks.reverse ++ prefixRanksFrom rank rs) := by
  induction rs generalizing row rank entries ranks with
  | nil => simp [scanBothAcc615, scanAuthoredFrom, prefixRanksFrom, List.reverse_cons]
  | cons r rs ih =>
    cases v : r.value <;>
      simp [scanBothAcc615, scanAuthoredFrom, prefixRanksFrom, isImplRow615,
        v, ih, List.reverse_cons, List.append_assoc]

def scanOriginalWithRanks615 (f : File) : List Entry × Array Nat :=
  let pair := scanBothAcc615 0 0 [] [] f.rows
  (pair.1,pair.2.toArray)

theorem fused_scan_keeps_the_full_entry_list_and_each_s2_ordinal
    (f : File) :
    scanOriginalWithRanks615 f = (scanAuthored f, originalOrdinalTable f) := by
  simp [scanOriginalWithRanks615, scanAuthored, originalOrdinalTable,
    fused_walk_exactly_reproduces_both_original_projections_after_every_prefix,
    tail_scan_replays_the_same_entries_after_any_original_prefix]

def lowerSchemeFromRanks615 (t : LexicalTransfer) (ranks : Array Nat) (q : Nat) :
    Option S4.Scheme := do
  let s ← t.file.rows[q]?
  let .call c := s.value | none
  let x ← S4.readItem t.file q c.operand
  return ⟨S2.makePrefixWithRanks615 t ranks q s c,S4.recRoster t.file,x⟩

theorem one_lexical_receipt_and_its_exact_ranks_preserve_the_entire_original_S4_scheme
    {b : ByteArray} {t : LexicalTransfer} (h : recoverLexicalTransfer b = some t) (q : Nat) :
    lowerSchemeFromRanks615 t (scanOriginalWithRanks615 t.file).2 q =
      S4.lowerOriginal b q := by
  have auth := (recoverLexicalTransfer_iff_original_reference.mp h).1
  have decode := (original_file_decoder_iff_actual_written_file b t.file).mpr auth
  rw [fused_scan_keeps_the_full_entry_list_and_each_s2_ordinal]
  have eqp : ∀ s c, S2.makePrefixWithRanks615 t (originalOrdinalTable t.file) q s c =
      S2.makePrefix t q s c := S2.one_ordinal_table_keeps_all_rows_edges_addresses_and_ordered_reservations t q
  cases at_ : t.file.rows[q]? with
  | none => simp [lowerSchemeFromRanks615,S4.lowerOriginal,decode,atStmt,at_]
  | some s =>
    cases v : s.value <;>
      simp [lowerSchemeFromRanks615,S4.lowerOriginal,decode,atStmt,S2.lowerOriginal,h,at_,v,
        Bind.bind,Option.bind_some,eqp]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RankShare615
