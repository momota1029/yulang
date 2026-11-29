import Yulang.GeneralDeclarativeI65I74G10AutomaticPlainArgument524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeHead320 (Equation)

def synthesizePlainTape524 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) :
    Nat → Nat → Option (List PlainArgumentPacket518)
  | _,0 => some []
  | i,k+1 => do
    let head ← synthesizePlainArgument524 f rows i
    let tail ← synthesizePlainTape524 f rows (i+1) k
    pure (head::tail)

theorem a_computed_plain_tape_contains_every_argument_at_its_actual_position524
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (i n : Nat) (packets : List PlainArgumentPacket518)
    (yes : synthesizePlainTape524 f rows i n = some packets) :
    packets.length = n ∧ Nonempty (OriginalPlainArgumentTape518 f rows i packets) := by
  induction n generalizing i packets with
  | zero =>
    have same : [] = packets := Option.some.inj yes
    subst packets
    exact ⟨rfl,⟨.nil⟩⟩
  | succ k ih =>
    obtain ⟨head,read,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨tail,later,got⟩ := Option.bind_eq_some_iff.mp rest
    have eq : head::tail = packets := Option.some.inj got
    subst packets
    obtain ⟨same,⟨proof⟩⟩ := a_computed_plain_argument_reads_only_its_original_typed_frame_and_rows524 f rows i head read
    obtain ⟨size,⟨tape⟩⟩ := ih (i+1) tail later
    exact ⟨by simp [size],⟨.cons same proof tape⟩⟩

theorem an_independent_exact_plain_tape_can_be_synthesized_for_each_original_argument524
    {s : I72.State} {q : I72.Request} {f : AuthoredBodyFrame393 s.core q} {rows : List Equation}
    {i packets} (t : OriginalPlainArgumentTape518 f rows i packets) :
    (synthesizePlainTape524 f rows i packets.length).isSome = true := by
  induction t with
  | nil => rfl
  | cons slot a _ ih =>
    have first := every_independent_supported_plain_argument_is_found_by_its_finite_source_inventory524 a
    rw [slot] at first
    obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨v,k⟩ := Option.isSome_iff_exists.mp ih
    simp [synthesizePlainTape524,h,k]

def synthesizeCompletePlainHead524 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) : Option (List PlainArgumentPacket518) :=
  if 0 < q.demand.arguments.length ∧ q.demand.arguments.length = f.decl.head.length then
    synthesizePlainTape524 f rows 0 q.demand.arguments.length
  else none

theorem an_automatic_complete_plain_head_reads_through_the_existing_exact_head_reader524
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (packets : List PlainArgumentPacket518) (seen : synthesizeCompletePlainHead524 f rows = some packets) :
    ∃ h : PlainWholeHead518 f rows packets, readPlainWholeHead518 f rows packets = some h := by
  unfold synthesizeCompletePlainHead524 at seen
  split at seen
  · rename_i arity
    obtain ⟨length,⟨tape⟩⟩ := a_computed_plain_tape_contains_every_argument_at_its_actual_position524
      f rows 0 q.demand.arguments.length packets seen
    let h : PlainWholeHead518 f rows packets := ⟨tape,length.symm ▸ arity.1,length,length.trans arity.2⟩
    exact ⟨h,readiness_in_every_original_plain_argument_is_exact_for_the_full_head_reader518 h⟩
  · contradiction

theorem synthesize_complete_plain_head_is_defined_iff_there_is_an_independent_supported_whole_head524
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) :
    (synthesizeCompletePlainHead524 f rows).isSome = true ↔
      ∃ packets, Nonempty (PlainWholeHead518 f rows packets) := by
  constructor
  · intro yes
    obtain ⟨packets,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨proof,_⟩ := an_automatic_complete_plain_head_reads_through_the_existing_exact_head_reader524 f rows packets found
    exact ⟨packets,⟨proof⟩⟩
  · rintro ⟨packets,⟨h⟩⟩
    have good : 0 < q.demand.arguments.length ∧ q.demand.arguments.length = f.decl.head.length :=
      ⟨h.argumentCount ▸ h.nonempty,h.argumentCount.symm.trans h.patternCount⟩
    have found := an_independent_exact_plain_tape_can_be_synthesized_for_each_original_argument524 h.supplied
    rw [h.argumentCount] at found
    rw [synthesizeCompletePlainHead524,ite_eq_left good]
    exact found

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
