import Yulang.GeneralDeclarativeI65I74SurfaceLexemeRec591

/-! Non-ASCII regression: equal byte width does not imply equal token,
and the offset after a multibyte prefix is measured in bytes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

def utf8Control : File := ⟨"λ=\"αβ\";\n", []⟩

theorem multibyte_prefix_and_equal_width_cannot_forge_the_literal :
    "λ=".utf8ByteSize = 3 ∧
    (quoted "αβ").utf8ByteSize = (quoted "seed").utf8ByteSize ∧
    BytesAt utf8Control ⟨3,9⟩ (quoted "αβ") ∧
    ¬ BytesAt utf8Control ⟨3,9⟩ (quoted "seed") := by
  have real : BytesAt utf8Control ⟨3,9⟩ (quoted "αβ") :=
    child_bytes_of_spelling (outer := ⟨0,10⟩) (pre := "λ=") (post := ";")
      (by decide) (by decide) (by decide)
  exact ⟨by decide,by decide,real,fun wrong =>
    (by decide : quoted "αβ" ≠ quoted "seed") (token_at_one_original_span_is_unique real wrong)⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
