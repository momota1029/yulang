import Join661
import Yulang.I137C661TokenLex

namespace I137Prefix661

private def slashTail : String := "my released = [grain::sprout].pack () //\n"
private def openTail : String := "my released = [grain::sprout].pack () /*\n"

private theorem openTailTrace : Reads initial openTail.toList ⟨.block 0, []⟩ := by
  apply run_sound (fuel := 48)
  rfl

private theorem slashTailTrace : Reads initial slashTail.toList initial := by
  apply run_sound (fuel := 48)
  rfl

/-- After any otherwise root-valid prefix, replacing only the inert
line-comment marker by an unmatched block-comment marker does not change
the terminal start offset, but it invalidates the incoming root state.
Both prefix strings end in LF, so neither tokenizes at a guessed offset. -/
theorem same_position_opposite_boundary661 (before : String)
    (initialBefore : RootWritten before.toList) :
    (before ++ openTail).utf8ByteSize = (before ++ slashTail).utf8ByteSize ∧
      ¬ RootWritten (before ++ openTail).toList ∧ RootWritten (before ++ slashTail).toList := by
  have equalTail : openTail.utf8ByteSize = slashTail.utf8ByteSize := rfl
  rw [String.utf8ByteSize_append,String.utf8ByteSize_append,
      String.toList_append,String.toList_append]
  refine ⟨congrArg (before.utf8ByteSize + ·) equalTail,?_,?_⟩
  · intro h
    have reached := reads_append_line initialBefore.2 (Or.inr initialBefore.1) openTailTrace
    have x := run_complete reached _ (Nat.le_refl _)
    have y := run_complete h.2 _ (Nat.le_refl _)
    have impossible := Option.some.inj (x.symm.trans y)
    contradiction
  · refine ⟨by rw [List.getLast?_append]; rfl,?_⟩
    exact reads_append_line initialBefore.2 (Or.inr initialBefore.1) slashTailTrace

#print axioms same_position_opposite_boundary661

end I137Prefix661

namespace I137Terminal661

/-- Only an independent relation for this plain argument fragment, not
a theorem about all Yulang conditional expressions. -/
theorem malformed_fixture_no_witness661 :
    ¬ ByteLineWritten "my answer = ({slot: wind released}).render (if else)" := by
  intro h
  have hw := (written_line_exact _).mpr h
  change false = true at hw
  contradiction

theorem spaced_fixture_has_witness661 :
    ByteLineWritten "my answer  = ({slot: wind released}).render (cobalt::blue)" := by
  apply (written_line_exact _).mp
  rfl

#print axioms malformed_fixture_no_witness661
#print axioms spaced_fixture_has_witness661

end I137Terminal661
