import Yulang.GeneralDeclarativeI65I74SurfaceA2S3S2Link600

/-! S2 and S3 compose without adding a source assumption. The consumer
comparison only constrains a packet *if* another stage supplies it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open S1 S1.File596
open InputCoordinates475 (registryAt)

theorem written_call_produces_independent_prewriting_and_typed_declaration_certificates
    {bytes : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile bytes f) (call : CallAt f q c) :
    ∃ raw rows, S2.lowerOriginal bytes q = some raw ∧
      S2.ExactPrefix f q c raw ∧ lowerOriginal bytes = some rows ∧
      ExactTable f rows ∧ GeneralDeclarations.Checked (registryOf f rows) ∧
      S2.checkPrefix bytes q raw = true ∧ checkOriginal bytes rows = true := by
  obtain ⟨p,hit,exactP⟩ := S2.unchanged_scoped_s2_ordinary_source_lowering_holds bytes f q c auth call
  obtain ⟨rs,got,exactR⟩ := unchanged_scoped_s3_original_declaration_lowering_holds bytes f auth
  refine ⟨p,rs,hit,exactP,got,exactR,exact_S3_table_is_an_independently_checked_registry exactR,?_,?_⟩
  · exact S2.checkPrefix_iff_output_of_the_same_original_bytes.mpr hit
  · simp [checkOriginal,got]

theorem any_later_I116_SourcePacket_uses_the_same_plain_declaration_rows
    {bytes : ByteArray} {f : File} {q : Nat} {c : Call} {p : Packet} {rs : List TypedRow}
    (auth : AuthoredFile bytes f) (table : lowerOriginal bytes = some rs)
    (later : I116.SourcePacket f q c p) :
    registryAt p.problem = (registryOf f rs).declarations := by
  have h := (lower_original_iff_exact_typed_table auth).mp table
  have ⟨_,_,_,_,_,_,_,reg,_,_,_⟩ := later
  exact Option.some.inj (reg.symm.trans h.interface)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
