import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Goal626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Independent622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureWire622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Composition622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyCounter623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120

theorem positive_authored626 : AuthoredCompletedRelease120 exFile 15 exClaim exReference :=
  ⟨exAuthoredCompletedRelease,⟨"左",rfl⟩,⟨"right",rfl⟩⟩

theorem fixed_target_applies_to_positive626 (h : ScopedCanonicalLiteralTerminalReleaseI120) :
    ∃ w, ExactReleaseWire622 exFile exClaim exReference w ∧
      checkOriginal positiveBytes 15 exClaim w = true :=
  (h positiveBytes 15).1 exFile positive_original_canonical exClaim exReference
    positive_authored626 exOriginalAfterRead

theorem positive_exact_receipt626 :
    CanonicalSource positiveBytes exFile 15 ∧
    AuthoredCompletedRelease120 exFile 15 exClaim exReference ∧
    OriginalAfterRead622 exFile exClaim exReference ∧
    ExactReleaseWire622 exFile exClaim exReference exWire ∧
    checkOriginal positiveBytes 15 exClaim exWire = true :=
  ⟨positive_original_canonical,positive_authored626,exOriginalAfterRead,
    positive_wire_has_independent_evidence,actual_post_release_wire_accepts positive_assembled_bytes622⟩

/-- Witness-independent: the same authored selection and actual row force
the constructor body, regardless of the proposed declarative witness. -/
theorem c623_mutation_fails_authored626 (x : OriginalRelease) :
    ¬ AuthoredCompletedRelease120 C623Body.exFile 15 C623Body.exClaim x := by
  rintro ⟨h,⟨s,hs⟩,_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := h
  have hp : C623Body.exFile[C623Body.exClaim.left]? = some (.impl C623Body.leftSeed) := rfl
  rw [ImpAt,hp] at hl
  have eq : C623Body.leftSeed = x.leftImpl := Row.impl.inj (Option.some.inj hl)
  rw [← eq] at hs
  change Body.ctor "rose" "one" = Body.string s at hs
  contradiction

theorem c623_exact_bytes_fail_authored626 :
    CanonicalSource C623Body.positiveBytes C623Body.exFile 15 ∧
    (∀ x, ¬ AuthoredCompletedRelease120 C623Body.exFile 15 C623Body.exClaim x) ∧
    (∀ w, checkOriginal C623Body.positiveBytes 15 C623Body.exClaim w = false) :=
  ⟨C623Body.positive_original_canonical,c623_mutation_fails_authored626,C623Body.all_wires_rejected⟩

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
