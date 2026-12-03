import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RankShare615
import Yulang.GeneralDeclarativeI65I74SurfaceA2Actual594

/-! One source index supplies the ordered S2 recursive rows, S4 roster,
and actual operand read. Neither the independent witness nor the
meaning of recursive types is changed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.SourceRoster616
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located RecBinder)

def recAtOffset (rs : List (Located Stmt)) (k i : Nat) : Option (Nat × RecBinder) := do
  let s ← rs[i]?
  S2.recursiveAt (s,k+i)

theorem direct_recursive_rows_recover_original_position_and_span_in_order
    (rs : List (Located Stmt)) (start : Nat) :
    (rs.zipIdx start).filterMap S2.recursiveAt =
      (List.range rs.length).filterMap (recAtOffset rs start) := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    have h : (fun i => recAtOffset (r :: rs) start i.succ) =
          recAtOffset rs (start+1) := by
      funext i
      simp [recAtOffset,Nat.add_comm,Nat.add_left_comm,Nat.succ_eq_add_one]
    rw [List.zipIdx_cons,List.filterMap_cons,List.length_cons,List.range_succ_eq_map,
      List.filterMap_cons,List.filterMap_map,Function.comp_def,h,← ih]
    simp [recAtOffset]

theorem the_S2_recursive_list_is_exactly_the_original_S4_recursive_roster (f : File) :
    (f.rows.zipIdx).filterMap S2.recursiveAt = S4.recRoster f := by
  rw [direct_recursive_rows_recover_original_position_and_span_in_order]
  unfold S4.recRoster I116.positions
  congr 1
  funext i
  simp only [recAtOffset,Nat.zero_add,I116.authoredRecAt]
  cases h : f.rows[i]? with
  | none => rfl
  | some s => cases h : s.value <;> simp [S2.recursiveAt,h,Bind.bind,Option.bind_some]


open S1 S1.File596 S1.Frame597
open S5.Inspect.RankShare615

def prefixWithSourceRoster616 (t : LexicalTransfer) (ranks : Array Nat) (q : Nat)
    (s : Located Stmt) (c : Call) (source : List (Located Stmt × Nat))
    (recs : List (Nat × RecBinder)) : S2.Prefix :=
  let rows := .root q (c.span s.span) ::
    (source.filterMap (S2.writtenItem q c.operand) ++ recs.map fun (i,r) => .recursiveRhs i r)
  let edges := (recs.map fun (i,_) => (SurfaceA1Goal570.rhsType i,SurfaceA1Goal570.returned i)) ++
    recs.flatMap (S2.transferEdges q c.operand)
  ⟨q,rows,edges,List.range rows.length,List.range edges.length,[],
    t.children.filterMap (S2.reservationWithOrdinalTable t.file ranks)⟩


def firstWrittenVariant (source : List (Located Stmt × Nat)) (n tag : String) : Option Nat :=
  (source.find? fun x => x.1.value == .enum n tag).map Prod.snd

theorem the_direct_named_search_keeps_the_first_exact_original_source_position
    (rs : List (Located Stmt)) (k : Nat) (n tag : String) :
    firstWrittenVariant (rs.zipIdx k) n tag =
      ((List.range rs.length).find? (fun i =>
        (rs[i]?).map Located.value == some (.enum n tag))).map (k+·) := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    have h : ((fun i => ((r :: rs)[i]?).map Located.value == some (.enum n tag)) ∘ Nat.succ) =
        fun i => (rs[i]?).map Located.value == some (.enum n tag) := by
      funext i
      simp
    have h0 : (((r :: rs)[0]?).map Located.value == some (.enum n tag)) =
        (r.value == .enum n tag) := rfl
    unfold firstWrittenVariant
    rw [List.zipIdx_cons,List.length_cons,List.range_succ_eq_map,List.find?_cons,
      List.find?_cons,List.find?_map,h,h0]
    cases q : r.value == .enum n tag with
    | true => rfl
    | false =>
      change firstWrittenVariant (rs.zipIdx (k+1)) n tag =
        ((List.find? _ (List.range rs.length)).map Nat.succ).map (k+·)
      rw [ih,Option.map_map]
      congr 1
      funext j
      exact Nat.add_right_comm k 1 j


def readSourceItem616 (source : List (Located Stmt × Nat)) (recs : List (Nat × RecBinder)) (q : Nat) :
    SurfaceA1Goal570.Operand → Option S4.ItemOrigin
  | .variant name tag => (firstWrittenVariant source name tag).map (fun i => .named i name tag)
  | .recCall name _ =>
    ((recs).find? (fun ir => ir.1 < q && ir.2.name == name)).map
      (fun ir => .recursive ir.1 ir.2)

theorem reading_the_original_recursive_operand_from_the_same_roster_preserves_identity
    (f : File) (q : Nat) (o : SurfaceA1Goal570.Operand) :
    readSourceItem616 f.rows.zipIdx ((f.rows.zipIdx).filterMap S2.recursiveAt) q o = S4.readItem f q o := by
  rw [the_S2_recursive_list_is_exactly_the_original_S4_recursive_roster]
  cases o with
  | recCall n a => rfl
  | variant n tag =>
    simp [readSourceItem616,the_direct_named_search_keeps_the_first_exact_original_source_position,
      S4.readItem,I116.positions,atStmt]

def lowerWithSourceRoster616 (t : LexicalTransfer) (ranks : Array Nat) (q : Nat) : Option S4.Scheme := do
  let s ← t.file.rows[q]?
  let .call c := s.value | none
  let source := t.file.rows.zipIdx
  let recs := source.filterMap S2.recursiveAt
  let item ← readSourceItem616 source recs q c.operand
  return ⟨prefixWithSourceRoster616 t ranks q s c source recs,recs,item⟩

theorem sharing_the_recursive_list_preserves_the_entire_ranked_correlated_scheme
    (t : LexicalTransfer) (ranks : Array Nat) (q : Nat) :
    lowerWithSourceRoster616 t ranks q = lowerSchemeFromRanks615 t ranks q := by
  cases at_ : t.file.rows[q]? with
  | none => simp [lowerWithSourceRoster616,lowerSchemeFromRanks615,at_]
  | some s =>
    cases v : s.value <;>
      simp only [lowerWithSourceRoster616,lowerSchemeFromRanks615,at_,v,Bind.bind,Option.bind_some,
        reading_the_original_recursive_operand_from_the_same_roster_preserves_identity] <;>
      try rfl
    rename_i c
    have hp : prefixWithSourceRoster616 t ranks q s c t.file.rows.zipIdx
        ((t.file.rows.zipIdx).filterMap S2.recursiveAt) = S2.makePrefixWithRanks615 t ranks q s c := rfl
    rw [hp,the_S2_recursive_list_is_exactly_the_original_S4_recursive_roster]


open SurfaceA2Goal594.Actual

def twoSameFieldOwners616 : File :=
  let callOther : Call := ⟨"later",.recCall "spin" 0,"keep"⟩
  let spin : Rec := ⟨"spin","n","next","spin","n"⟩
  fileOf ((rows (.outVar "r") (.outVar "r") keepCall).take 11 ++
    [.recursive spin,.call keepCall,.call callOther])

def observeSourceRoster616 (b : ByteArray) (q : Nat) :
    Option (List Nat × Nat × String × String) := do
  let t ← recoverLexicalTransfer b
  let s ← lowerWithSourceRoster616 t (scanOriginalWithRanks615 t.file).2 q
  let .recursive i r := s.item | none
  return (s.recs.map Prod.fst,i,r.name,r.field)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem two_actual_same_field_recursive_calls_choose_their_own_written_owner :
    observeSourceRoster616 twoSameFieldOwners616.text.toByteArray 12 =
      some ([10,11],10,"loop","next") ∧
    observeSourceRoster616 twoSameFieldOwners616.text.toByteArray 13 =
      some ([10,11],11,"spin","next") := by
  have scopeOK : SyntaxScope twoSameFieldOwners616 := by
    apply (syntaxScope_fileOf_iff_grammar _).mpr
    decide
  have auth := authored_scope_has_exact_range scopeOK
  obtain ⟨t,received,fixedFile,_,_⟩ :=
    scoped_s1_source_transfer_holds twoSameFieldOwners616.text.toByteArray
      twoSameFieldOwners616 auth
  simp only [observeSourceRoster616, received, Bind.bind, Option.bind_some,
    lowerWithSourceRoster616, fixedFile]
  constructor <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.SourceRoster616
