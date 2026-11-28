import Yulang.GeneralDeclarativeI65I74OriginalRawTailRoster493

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessDeclaredState357 (point authoredRegistry)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarations (Declaration)
open GeneralNominalCenteredHeadMatExpressions (translate translateMany)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralNominalMaterialization (Mode)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)

def literalTailCapture494 (binder slot : Nat) (name : Nat) : Capture :=
  if name = binder then point slot else point 0

theorem literal_tail_capture_at_binder494 (binder tail : Nat) :
    literalTailCapture494 binder tail binder = point tail := by
  simp [literalTailCapture494]

theorem literal_tail_capture_keeps_the_same_slot494 (binder tail : Nat) (mode : Mode) :
    byMode (literalTailCapture494 binder tail binder) mode = tail := by
  rw [literal_tail_capture_at_binder494]
  cases mode <;> rfl

/-- The ordered head reads the actual record/int rows. A capture read of
the raw right-hand name is reflexive; there is no assigned residual value. -/
theorem literalTailSourceHead494 {p : FullProblem} {w : OpenWire} {a : RawTailNames493}
    {c : RawTailCandidateClaim493} {d : Declaration}
    (raw : OriginalRawTailFragment493 p.old w a)
    (shape : TailCandidateLocalShape493 p a c d) :
    CommonRoleOutermostResolver.All₂
      (GeneralDeclarativeI65.DeepHead p.old.state.core
        (literalTailCapture494 c.binder a.tail))
      p.old.root.demand.arguments d.head := by
  let capture := literalTailCapture494 c.binder a.tail
  have compiler : translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot)
      (openHead a.label c.intName c.binder) = some (.record a.label (.primitive (.scalar .int) []) (.variable c.binder)) := by
    simp [openHead,translate,translateMany,shape.2.2.2.2.2.2]
  change CommonRoleOutermostResolver.All₂ _ p.old.root.demand.arguments d.head
  rw [raw.1,shape.2.1]
  refine .cons (.ordinary ⟨⟨.refl _,.refl _⟩,_,compiler,.direct (.structural ?_)⟩) .nil
  refine .record raw.2.2.2.2.2.2.1
    (.primitive (n := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      raw.2.2.2.2.2.2.2.1 (fun i => Fin.elim0 i)) (.capture ?_ ?_)
  · rw [show byMode (capture c.binder) .actual = a.tail from
      literal_tail_capture_keeps_the_same_slot494 _ _ _]
    exact .refl _
  · rw [show byMode (capture c.binder) .actual = a.tail from
      literal_tail_capture_keeps_the_same_slot494 _ _ _]
    exact .refl _


/-- Tied to the named original candidate, not whichever candidate might
eventually be chosen. Includes the actual ordered where row. -/
def OriginalLiteralTailSource494 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) (d : Declaration) : Prop :=
  OriginalRosterCell485 p c.index (c.ordinal,d) ∧
  d.requirements = [tailRequirement p.old.root.demand.role c.binder c.clause] ∧
  CommonRoleOutermostResolver.All₂
    (GeneralDeclarativeI65.DeepHead p.old.state.core (literalTailCapture494 c.binder a.tail))
    p.old.root.demand.arguments d.head

theorem checked_candidate_reads_original_literal_tail_source494 {p : FullProblem}
    {w : OpenWire} {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true) :
    ∃ d, OriginalLiteralTailSource494 p a c d := by
  obtain ⟨raw,_,_,d,slot,shape⟩ := checkedOriginalIsolatedTailCandidate493_sound checked
  exact ⟨d,slot,shape.2.2.1,literalTailSourceHead494 raw shape⟩

theorem original_literal_tail_source_is_at_most_one_declaration494
    {p : FullProblem} {a : RawTailNames493} {c : RawTailCandidateClaim493} {d e : Declaration}
    (left : OriginalLiteralTailSource494 p a c d)
    (right : OriginalLiteralTailSource494 p a c e) : d = e := by
  have l := (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr left.1
  have r := (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr right.1
  exact congrArg Prod.snd (Option.some.inj (l.symm.trans r))

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
