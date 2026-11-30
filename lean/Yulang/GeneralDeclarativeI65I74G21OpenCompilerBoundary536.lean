import Yulang.GeneralDeclarativeI65I74G21PhysicalSeat536
import Yulang.GeneralDeclarativeI65I74G21CenteredBoundary536
import Yulang.GeneralDeclarativeI65I74G08OpenArgumentStart519

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.PreparedDeclarations463 (CheckedTable readOriginalHead)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.WholeMerge517 (readOriginalOpenStart519)
open GeneralDeclarativeI65.I72.AuthoredInspectQuery456 (compile_query_exact)

theorem supported_nonunary_projection_cannot_be_replayed_by_the_old_original_head_reader536
    {p : FullProblem} {w tape out}
    (view : projectOriginalMixedHead p.old.state.core p.old.root w tape = some out)
    (nonunary : tape.length ≠ 1) :
    readOriginalHead p.old ⟨w.candidateOrdinal,w.argumentOrdinal⟩ = none := by
  obtain ⟨a,_,missing⟩ := positive_nonunary_projection_has_no_original_open_compiler_read536 view nonunary
  cases h : readOriginalHead p.old ⟨w.candidateOrdinal,w.argumentOrdinal⟩ with
  | none => rfl
  | some found =>
    have loc : found.location = ⟨w.candidateOrdinal,w.argumentOrdinal⟩ := by
      unfold readOriginalHead at h
      repeat' first | (cases h; rfl) | split at h | contradiction
    have vis := found.actualVisible
    rw [loc] at vis
    have sameDecl : found.declaration = a.decl := Option.some.inj (vis.symm.trans a.candidateAt)
    have head := found.actualHead
    rw [loc,sameDecl] at head
    have samePattern : found.original = a.written := Option.some.inj (head.symm.trans a.headAt)
    have result := (compile_query_exact ..).mpr found.compiled
    rw [samePattern,missing] at result
    cases result

theorem supported_nonunary_projection_is_unread_by_the_old_signed_start536
    {p : FullProblem} {w tape out}
    (view : projectOriginalMixedHead p.old.state.core p.old.root w tape = some out)
    (nonunary : tape.length ≠ 1)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (coord : Fin n) :
    readOriginalOpenStart519 p gd pos w.candidateOrdinal w.argumentOrdinal coord = none := by
  have missing := supported_nonunary_projection_cannot_be_replayed_by_the_old_original_head_reader536 view nonunary
  unfold readOriginalOpenStart519
  split
  · rfl
  · simp [missing,Option.bind]

end Yulang.G21OriginalKind535
