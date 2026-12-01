import Yulang.GeneralDeclarativeI65I74G21WrittenCaptureHalves547
import Yulang.GeneralDeclarativeI65I74G21BalancedPairCompleteness547

namespace Yulang.G21OriginalKind535.FixedEffect545
open Yulang.G21OriginalKind535.SharedPlace546

def orientKnownHalves (a b : WrittenCaptureHalf) : Option (WrittenCaptureHalf × WrittenCaptureHalf) :=
  if b.header = a.header ∧ b.isBefore ≠ a.isBefore then
    if a.isBefore then some (a,b) else some (b,a)
  else none

theorem matchability_of_two_read_halves_is_exactly_one_header_and_two_opposite_roles
    (a b : WrittenCaptureHalf) :
    (orientKnownHalves a b).isSome = true ↔ b.header = a.header ∧ b.isBefore ≠ a.isBefore := by
  unfold orientKnownHalves
  split
  · split <;> simp_all
  · simp_all

theorem orienting_supported_halves_preserves_their_multiplicity
    (a b x y : WrittenCaptureHalf) (done : orientKnownHalves a b = some (x,y)) :
    [a,b].Perm [x,y] := by
  unfold orientKnownHalves at done
  split at done
  · split at done
    · cases Option.some.inj done
      exact List.Perm.refl _
    · cases Option.some.inj done
      exact List.Perm.swap _ _ _
  · cases done

theorem an_oriented_supported_half_pair_really_compiles_as_original_visible_syntax
    (a b x y : WrittenCaptureHalf) (done : orientKnownHalves a b = some (x,y)) :
    (readCapturedCore [x.view,y.view]).isSome = true := by
  cases a with
  | before ha na =>
    cases b with
    | before hb nb => simp [orientKnownHalves,WrittenCaptureHalf.isBefore] at done
    | after hb da ri db ro hda hdb =>
      by_cases h : hb = ha
      · subst hb
        simp [orientKnownHalves,WrittenCaptureHalf.header,WrittenCaptureHalf.isBefore] at done
        obtain ⟨rfl,rfl⟩ := done
        simp [WrittenCaptureHalf.view,readCapturedCore,readCapturedView,hda,hdb]
      · simp [orientKnownHalves,WrittenCaptureHalf.header,h] at done
  | after ha da ri db ro hda hdb =>
    cases b with
    | before hb nb =>
      by_cases h : hb = ha
      · subst hb
        simp [orientKnownHalves,WrittenCaptureHalf.header,WrittenCaptureHalf.isBefore] at done
        obtain ⟨rfl,rfl⟩ := done
        simp [WrittenCaptureHalf.view,readCapturedCore,readCapturedView,hda,hdb]
      · simp [orientKnownHalves,WrittenCaptureHalf.header,h] at done
    | after hb ba br bb bs hba hbb => simp [orientKnownHalves,WrittenCaptureHalf.isBefore] at done

end Yulang.G21OriginalKind535.FixedEffect545
