import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RosterBytes616

/-! Recover a shared file preparation from actual original bytes.
Only the call-dependent scheme and solving remain per ordered position.
The shared inputs are internal data, not a certification entry. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617

open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 Childless PostOutput Packet609 Canonical610 Routed611 OnePrep612 RoleScan613 RootReuse614 RankShare615 RosterShare616 SourceRoster616
open SurfaceA1Goal570 (Located RecBinder)

structure SharedInput where
  origins : LexicalTransfer
  entries : List Entry
  declarations : List S3.TypedRow
  source : List (Located Stmt × Nat)
  recs : List (Nat × RecBinder)
  reservations : List S2.Reservation

def buildSharedInput (b : ByteArray) : Option SharedInput := do
  let t ← recoverLexicalTransfer b
  let views := scanOriginalWithRanks615 t.file
  let declarations ← views.1.mapM (S3.emit t.file)
  let source := t.file.rows.zipIdx
  let recs := source.filterMap S2.recursiveAt
  let reservations := t.children.filterMap (S2.reservationWithOrdinalTable t.file views.2)
  return ⟨t,views.1,declarations,source,recs,reservations⟩

def schemeAt (x : SharedInput) (q : Nat) : Option Scheme := do
  let s ← x.origins.file.rows[q]?
  let .call c := s.value | none
  let item ← readSourceItem616 x.source x.recs q c.operand
  let rows := .root q (c.span s.span) ::
    (x.source.filterMap (S2.writtenItem q c.operand) ++ x.recs.map fun (i,r) => .recursiveRhs i r)
  let edges := (x.recs.map fun (i,_) => (SurfaceA1Goal570.rhsType i,SurfaceA1Goal570.returned i)) ++
    x.recs.flatMap (S2.transferEdges q c.operand)
  return ⟨⟨q,rows,edges,List.range rows.length,List.range edges.length,[],x.reservations⟩,x.recs,item⟩

def prepareAt (x : SharedInput) (q : Nat) : Option (Prepared × List Entry) := do
  let scheme ← schemeAt x q
  let leastModel ← solveAssignment scheme bottomParams
  return (⟨x.origins,x.declarations,scheme,leastModel⟩,x.entries)

theorem preparing_from_the_shared_source_matches_the_single_original_preparation
    (b : ByteArray) (q : Nat) :
    (buildSharedInput b).bind (fun x => prepareAt x q) = prepareFromSourceRoster616 b q := by
  cases h : recoverLexicalTransfer b with
  | none => simp [buildSharedInput,prepareAt,prepareFromSourceRoster616,h]
  | some x =>
    cases ds : (scanOriginalWithRanks615 x.file).1.mapM (S3.emit x.file) with
    | none => simp [buildSharedInput,prepareAt,prepareFromSourceRoster616,h,ds]
    | some d =>
      simp only [buildSharedInput,prepareFromSourceRoster616,h,ds,Bind.bind,Option.bind_some]
      rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617
