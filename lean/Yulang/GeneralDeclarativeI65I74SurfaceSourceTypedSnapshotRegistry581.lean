import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotShapes581
import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577

/-! An actual registry head has a written constructor source, before
ordinary comparison or election. Its address is the original one,
not a post-filter ordinal or an unrelated expression with that shape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralSourceMetadataRows291 (Row Class)
open Boundary577 (original_ordinal_is_covered)

def TypedWrittenHead (f : File) (statement : Nat) (src : Head) (target : Pattern) : Prop :=
  match src with
  | .named n =>
      ∃ owner tag, WrittenTypeClass f (key owner) (.writtenNullaryEnum owner n tag) ∧
        target = .app (key owner) []
  | .list _ =>
      WrittenTypeClass f listKey .standardList ∧ target = .app listKey [.var (key statement)]

theorem original_head_agrees_with_written_type_class
    {f : File} {i : Nat} {src : Head} {target : Pattern} :
    HeadOf f i src target ↔ TypedWrittenHead f i src target := by
  cases src with
  | named n =>
    constructor
    · rintro ⟨owner,⟨tag,actual⟩,e⟩
      exact ⟨owner,tag,.enum actual,e⟩
    · rintro ⟨owner,tag,classification,e⟩
      obtain ⟨n',tag',orig,cls⟩ := written_type_class_at_source_iff.mp classification
      cases cls
      exact ⟨owner,⟨tag,orig⟩,e⟩
  | list binder =>
    exact ⟨fun h => ⟨.list,h⟩,fun h => h.2⟩

theorem every_original_impl_ordinal_has_a_correctly_typed_written_head
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {s : Stage}
    (es : ExactStage f q c p s) {i j : Nat} {d : Impl}
    (written : LookupImpl f i j d) :
    ∃ r pat, s.registry[i]? = some r ∧ r.source = j ∧ r.declaration.head = [pat] ∧
      TypedWrittenHead f j d.head pat := by
  obtain ⟨r,h,rj,registry,_,_⟩ := original_ordinal_is_covered es written
  obtain ⟨pat,bySource,list⟩ := registry.2.2.1
  exact ⟨r,pat,h,rj,list,original_head_agrees_with_written_type_class.mp bySource⟩

theorem written_where_has_its_own_typed_parent_in_static_registry
    {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {s : Stage}
    (es : ExactStage f q c p s) {x : Receipt} (written : Original f q c x) :
    ∃ r, s.registry[x.parent.registryOrdinal]? = some r ∧
      r.source = x.parent.source ∧ r.declaration.head = [.app listKey [.var x.parent.binderKey]] ∧
      (∃ clause, r.whereClause = some clause ∧ clause.span = x.parent.clauseSpan) ∧
      ∃ row : Row, row ∈ s.bundle.snapshot.rows ∧ row.key = listKey ∧
        row.ctor.map (fun c => (c.name,c.parameters)) = some (listKey,[.type]) ∧
        row.classification = Class.unclassified := by
  obtain ⟨d,clause,loc,req,spanEq,_,listHead,binder⟩ := written.1
  obtain ⟨r,here,source,shape,_,actualWhere⟩ := original_ordinal_is_covered es loc
  obtain ⟨hp,originalHead,exactHead⟩ := shape.2.2.1
  rw [listHead] at originalHead
  change hp = .app listKey [.var (key x.parent.source)] at originalHead
  have listSnapshot := (static_snapshot_shape_replays_only_the_written_constructor es.metadata
    listKey [.type]).mp ⟨.standardList,.list,rfl⟩
  obtain ⟨row,_,inSnapshot,rkey,rshape,rclass⟩ := listSnapshot
  refine ⟨r,here,source,?_,⟨clause,actualWhere.trans req,spanEq.symm⟩,
    row,inSnapshot,rkey,rshape,rclass⟩
  rw [exactHead,originalHead,binder]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
