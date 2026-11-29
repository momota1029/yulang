import Yulang.GeneralDeclarativeI65I74G06MixedHead499
import Yulang.GeneralDeclarativeI65I74G06HeadNat499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)

private theorem bindSomeNat499 {α β : Type} (a : α) (run : α → Option β) :
    (some a >>= run) = run a := rfl

def encodeG06MixedHead499 : G06HeadWire499 → List Nat
  | .ordinary center => 0 :: encodeG06Center499 center
  | .native i j f => [1,i,j,f]

def parseG06MixedHead499 : Nat → List Nat → Option (G06HeadWire499 × List Nat)
  | 0,_ => none
  | f+1,0::more => do
    let (center,after) ← parseG06Center499 f more
    pure (.ordinary center,after)
  | _+1,1::i::j::f::more => some (.native i j f,more)
  | _,_ => none

theorem g06_mixed_head_codec_round_trip499 (w : G06HeadWire499)
    (suffix : List Nat) (fuel : Nat) (enough : (encodeG06MixedHead499 w).length ≤ fuel) :
    parseG06MixedHead499 fuel (encodeG06MixedHead499 w ++ suffix) = some (w,suffix) := by
  cases w with
  | native i j f =>
    cases fuel with
    | zero => simp [encodeG06MixedHead499] at enough
    | succ _ => rfl
  | ordinary center =>
    cases fuel with
    | zero => simp [encodeG06MixedHead499] at enough
    | succ f =>
      simp only [encodeG06MixedHead499,List.length_cons] at enough
      simp only [encodeG06MixedHead499,List.cons_append,parseG06MixedHead499]
      rw [g06_center_head_token_round_trip499 center suffix f (by omega)]
      rfl

def encodeG06MixedList499 : List G06HeadWire499 → List Nat
  | [] => [0]
  | h::t => 1 :: (encodeG06MixedHead499 h ++ encodeG06MixedList499 t)

def parseG06MixedList499 : Nat → List Nat → Option (List G06HeadWire499 × List Nat)
  | 0,_ => none
  | _+1,0::more => some ([],more)
  | f+1,1::more => do
      let (head,rest) ← parseG06MixedHead499 f more
      let (tail,after) ← parseG06MixedList499 f rest
      pure (head::tail,after)
  | _,_ => none

theorem g06_mixed_list_codec_round_trip499 (w : List G06HeadWire499)
    (suffix : List Nat) (fuel : Nat) (enough : (encodeG06MixedList499 w).length ≤ fuel) :
    parseG06MixedList499 fuel (encodeG06MixedList499 w ++ suffix) = some (w,suffix) := by
  induction w generalizing fuel suffix with
  | nil =>
    cases fuel with
    | zero => simp [encodeG06MixedList499] at enough
    | succ _ => rfl
  | cons h t ih =>
    cases fuel with
    | zero => simp [encodeG06MixedList499] at enough
    | succ f =>
      simp only [encodeG06MixedList499,List.length_cons,List.length_append] at enough
      simp only [encodeG06MixedList499,List.cons_append,List.append_assoc,parseG06MixedList499]
      rw [g06_mixed_head_codec_round_trip499 h _ f (by omega)]
      simp only [bindSomeNat499]
      rw [ih suffix f (by omega)]
      rfl

def checkG06OriginalMixedHeadNat499 {p : FullProblem} (a : G06OriginalSite498 p)
    (data : List Nat) : Bool :=
  match parseG06MixedList499 data.length data with
  | some (heads,[]) => checkG06OriginalMixedHeadList499 a heads
  | _ => false

theorem g06_original_deep_head_has_exact_mixed_nat_wire499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ data, checkG06OriginalMixedHeadNat499 a data = true) ↔ G06OriginalHeadSpan499 a := by
  constructor
  · rintro ⟨data,yes⟩
    cases read : parseG06MixedList499 data.length data with
    | none => simp [checkG06OriginalMixedHeadNat499,read] at yes
    | some res =>
      obtain ⟨w,rest⟩ := res
      cases rest with
      | nil =>
        exact (g06_original_mixed_head_receipts_are_exact499 a).mp
          ⟨w,by simpa [checkG06OriginalMixedHeadNat499,read] using yes⟩
      | cons _ _ => simp [checkG06OriginalMixedHeadNat499,read] at yes
  · intro actual
    obtain ⟨w,yes⟩ := (g06_original_mixed_head_receipts_are_exact499 a).mpr actual
    have read := g06_mixed_list_codec_round_trip499 w [] (encodeG06MixedList499 w).length (Nat.le_refl _)
    simp only [List.append_nil] at read
    exact ⟨encodeG06MixedList499 w,by simpa [checkG06OriginalMixedHeadNat499,read] using yes⟩

def checkG06ExactCorrelationNat499 {p : FullProblem} : G06ReadCorrelation498 p :=
  checkG06SourcePacket499 checkG06OriginalMixedHeadNat499 checkG06OriginalWhereNat499

/-- The original head, actual where child, written arguments, and all three
binder positions have a shared finite wire. No opaque correlation callback
is needed. This is a component of the fixed G06 goal, not its proof. -/
theorem original_g06_correlation_has_its_own_exact_finite_nat_reader499
    {p : FullProblem} (allow : G06FrameAuthority498 p) :
    G06CorrelationInputExact498 allow checkG06ExactCorrelationNat499 :=
  independently_exact_head_and_where_packets_supply_g06_correlation499
    (fun a _ => g06_original_deep_head_has_exact_mixed_nat_wire499 a)
    (fun a _ => original_g06_where_nat_wire_exact499 a)

theorem g06_exact_nat_wire_is_an_unrestricted_original_correlation_iff499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ data, checkG06ExactCorrelationNat499 a data = true) ↔ G06CorrelatedRead498 a := by
  let relation := original_g06_correlation_has_its_own_exact_finite_nat_reader499
    (p := p) (fun _ => True)
  exact ⟨fun ⟨w,yes⟩ => relation.1 a w trivial yes,fun h => relation.2 a trivial h⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
