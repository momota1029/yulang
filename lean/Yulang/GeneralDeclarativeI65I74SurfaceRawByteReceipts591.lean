import Yulang.GeneralDeclarativeI65I74SurfaceNominalLexeme591
import Yulang.GeneralDeclarativeI65I74SurfaceS3Raw578

/-! Read actual source tokens behind every generated equation in the finite
stage. A generated equation can have one or multiple written origins.
This does not interpret a generated equation as a user-written equality. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1.S2 S1.S2.S3

def RawSourceBytes (f : File) (q : Nat) (c : Call) (a : RawEquationSeed) : Prop :=
  (∃ row, f.statements[q]? = some row ∧ row.value = .invocation c ∧ CallBytes f row.span c) ∧
  match a.tag with
  | .receiver => a.row = RootRow q
  | .enumItem i => a.row = NamedItemRow q i ∧
      ∃ name tag row, c.item.value = .variant name tag ∧ f.statements[i]? = some row ∧
        row.value = .enum name tag ∧ BytesAt f row.span (EnumText name tag)
  | .recursiveRhs i => ∃ row r, f.statements[i]? = some row ∧
      row.value = .recursive r ∧ a.row = RecRhsRow i r ∧ RecBytes f row.span r

theorem original_raw_equation_has_exact_bytes {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {a : RawEquationSeed}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (h : OriginalRawEquationSeed f q c p a) :
    p.equations[a.ordinal]? = some a.row ∧ RawSourceBytes f q c a := by
  obtain ⟨atOrdinal,atSource⟩ := h
  refine ⟨atOrdinal,call_at_has_exact_original_tokens sc ca,?_⟩
  cases tag : a.tag with
  | receiver =>
    simpa only [tag] using atSource
  | enumItem i =>
    rw [tag] at atSource
    exact ⟨atSource.2,enum_item_has_original_enum_spelling sc atSource.1⟩
  | recursiveRhs i =>
    rw [tag] at atSource
    obtain ⟨binder,atBinder,eq⟩ := atSource
    obtain ⟨row,loc,asRec⟩ := Raw576.original_get_row atBinder
    exact ⟨row,binder,loc,asRec,eq,original_recursive_record_has_exact_source_tokens sc loc asRec⟩


theorem raw_seed_has_exact_authored_bytes {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {a : RawEquationSeed}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (rows : p.equations = Raw576.equations f q c) (ha : a ∈ Raw578.seeds f q c) :
    p.equations[a.ordinal]? = some a.row ∧ RawSourceBytes f q c a :=
  original_raw_equation_has_exact_bytes sc ca (Raw578.seeds_original rows ha)

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
