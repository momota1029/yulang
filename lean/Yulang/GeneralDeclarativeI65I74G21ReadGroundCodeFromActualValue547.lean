import Yulang.GeneralDeclarativeI65I74G21FrameGroundSharedAnswers547
import Init.Omega

/-! Read a bounded observation of the actual retained nominal value, not a
new assignment or a search through arbitrary row predicates. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open CommonNominalFullCarrier (Ty)

def readActualGroundCode : Nat → Ty → Option GroundPayloadCode
  | 0,_ => none
  | n+1,t =>
    match t with
    | .base b => some (.base b)
    | .pair (.node a) (.node b) => do
      let x ← readActualGroundCode n a
      let y ← readActualGroundCode n b
      pure (.pair x y)
    | _ => none

theorem a_code_read_from_the_actual_carrier_has_exactly_that_type_representation
    (n : Nat) (t : Ty) (c : GroundPayloadCode) (got : readActualGroundCode n t = some c) :
    c.meaning = t := by
  induction n generalizing t c with
  | zero => cases got
  | succ n ih =>
    simp only [readActualGroundCode] at got
    split at got
    · cases Option.some.inj got
      rfl
    · rename_i a b
      obtain ⟨x,hx,tail⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨y,hy,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      change (GroundPayloadCode.pair x y).meaning = _
      simp only [GroundPayloadCode.meaning,ih _ _ hx,ih _ _ hy]
    · cases got

def GroundPayloadCode.depth : GroundPayloadCode → Nat
  | .base _ => 1
  | .pair a b => 1 + max a.depth b.depth

theorem every_supported_ground_code_can_be_read_back_at_sufficient_depth
    (c : GroundPayloadCode) (n : Nat) (enough : c.depth ≤ n) :
    readActualGroundCode n c.meaning = some c := by
  induction c generalizing n with
  | base b =>
    cases n with
    | zero => simp [GroundPayloadCode.depth] at enough
    | succ n => rfl
  | pair a b ha hb =>
    cases n with
    | zero => simp [GroundPayloadCode.depth] at enough
    | succ n =>
      have hmax : max a.depth b.depth ≤ n := by
        change 1 + max a.depth b.depth ≤ n + 1 at enough
        omega
      have left := ha n (Nat.le_trans (Nat.le_max_left _ _) hmax)
      have right := hb n (Nat.le_trans (Nat.le_max_right _ _) hmax)
      simp [GroundPayloadCode.meaning,readActualGroundCode,left,right]

def finiteCodesFromActualValues (n : Nat) (seed : AuthoredAssignment541) :
    Nat → Option GroundPayloadCode :=
  fun name => readActualGroundCode n (seed name).1

theorem finite_codes_read_directly_from_old_values_always_certify_the_original_value_frame
    (n : Nat) (seed : AuthoredAssignment541) :
    groundedValueFrame (finiteCodesFromActualValues n seed) seed :=
  fun name code got => a_code_read_from_the_actual_carrier_has_exactly_that_type_representation
    n (seed name).1 code got

end Yulang.G21OriginalKind535.FixedEffect545
