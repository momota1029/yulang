import Yulang.GeneralDeclarativeI65I74OriginalWherePacket496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 OriginalRosterCell485
  roster_cell_reads_exactly_its_two_original_slots485)

def literalTailSeed497 (i ordinal : Nat) (d : Declaration) : Option RawTailCandidateClaim493 :=
  match d.head, d.requirements with
  | [.record _ (.app intName []) (.var binder)], [req] =>
      some ⟨i,ordinal,intName,binder,req.id⟩
  | _,_ => none

theorem literal_shape_supplies_its_own_seed497 {p : FullProblem} {a : RawTailNames493}
    {c : RawTailCandidateClaim493} {d : Declaration} (shape : TailCandidateLocalShape493 p a c d) :
    literalTailSeed497 c.index c.ordinal d = some c := by
  rcases c with ⟨i,o,n,b,k⟩
  simp [literalTailSeed497,shape.2.1,shape.2.2.1,openHead,tailRequirement]

def decodeTailCell497 (p : FullProblem) (a : RawTailNames493) (i ordinal : Nat)
    (d : Declaration) : Option RawTailCandidateClaim493 := do
  let claim ← literalTailSeed497 i ordinal d
  if checkTailCandidateLocalShape493 p a claim d then some claim else none

theorem literal_tail_seed_keeps_its_two_positions497 (i o : Nat) (d : Declaration)
    (c : RawTailCandidateClaim493) (ran : literalTailSeed497 i o d = some c) :
    c.index = i ∧ c.ordinal = o := by
  unfold literalTailSeed497 at ran
  split at ran
  · cases Option.some.inj ran; exact ⟨rfl,rfl⟩
  · contradiction

theorem decode_tail_cell_exact497 (p : FullProblem) (a : RawTailNames493)
    (i ordinal : Nat) (d : Declaration) (c : RawTailCandidateClaim493) :
    decodeTailCell497 p a i ordinal d = some c ↔
      c.index = i ∧ c.ordinal = ordinal ∧ TailCandidateLocalShape493 p a c d := by
  constructor
  · intro ran
    cases seed : literalTailSeed497 i ordinal d with
    | none => simp [decodeTailCell497,seed] at ran
    | some found =>
      by_cases ok : checkTailCandidateLocalShape493 p a found d = true
      · have same : found = c := by simpa [decodeTailCell497,seed,ok] using ran
        subst c
        refine ⟨(literal_tail_seed_keeps_its_two_positions497 _ _ _ _ seed).1,
          (literal_tail_seed_keeps_its_two_positions497 _ _ _ _ seed).2,?_⟩
        exact (checkTailCandidateLocalShape493_exact ..).mp ok
      · simp [decodeTailCell497,seed,ok] at ran
  · rintro ⟨rfl,rfl,shape⟩
    simp [decodeTailCell497,literal_shape_supplies_its_own_seed497 shape,
      (checkTailCandidateLocalShape493_exact ..).mpr shape]

def decodeOriginalTail497 (p : FullProblem) (a : RawTailNames493) (i : Nat) :
    Option RawTailCandidateClaim493 := do
  let (ordinal,d) ← rosterCell485 p i
  decodeTailCell497 p a i ordinal d

theorem decode_original_tail_exact497 (p : FullProblem) (a : RawTailNames493)
    (i : Nat) (c : RawTailCandidateClaim493) :
    decodeOriginalTail497 p a i = some c ↔
      c.index = i ∧ OriginalRosterTailCandidate493 p a c := by
  constructor
  · intro ran
    cases read : rosterCell485 p i with
    | none => simp [decodeOriginalTail497,read] at ran
    | some cell =>
      rcases cell with ⟨ordinal,d⟩
      have decoded : decodeTailCell497 p a i ordinal d = some c := by
        simpa [decodeOriginalTail497,read] using ran
      obtain ⟨idx,ord,shape⟩ := (decode_tail_cell_exact497 ..).mp decoded
      refine ⟨idx,d,?_,shape⟩
      rw [idx,ord]
      exact (roster_cell_reads_exactly_its_two_original_slots485 ..).mp read
  · rintro ⟨idx,d,cell,shape⟩
    have read := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
    rw [← idx]
    simp [decodeOriginalTail497,read,(decode_tail_cell_exact497 ..).mpr ⟨rfl,rfl,shape⟩]

theorem the_original_literal_cell_supplies_at_most_one_claim497
    {p : FullProblem} {a : RawTailNames493} {c d : RawTailCandidateClaim493}
    (atC : OriginalRosterTailCandidate493 p a c) (atD : OriginalRosterTailCandidate493 p a d)
    (sameIndex : c.index = d.index) : c = d := by
  have left := (decode_original_tail_exact497 p a c.index c).mpr ⟨rfl,atC⟩
  have right := (decode_original_tail_exact497 p a c.index d).mpr ⟨sameIndex.symm,atD⟩
  exact Option.some.inj (left.symm.trans right)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
