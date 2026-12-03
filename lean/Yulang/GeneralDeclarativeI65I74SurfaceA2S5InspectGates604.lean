import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectOuter604

/-! Short-circuit lemmas and one literal trace checker. These are
supporting computational facts, not a proof of the frozen independent
reference relation for all sources. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA1Goal570 (key itemType)
open S5

theorem empty_or_competing_ordinary_root_cannot_request_a_probe
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {ss : List Seat}
    (run : rosterOriginal b q = some (p,ss))
    (notSingle : ∀ x, ss ≠ [x]) :
    runOriginal b q = some .noUniqueRoot := by
  cases ss with
  | nil => simp [runOriginal,run]
  | cons s rest =>
    cases rest with
    | nil => exact False.elim (notSingle s rfl)
    | cons t tail => simp [runOriginal,run]

theorem a_root_with_no_written_requirement_skips_the_actual_head_read
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {s : Seat} {row : S3.TypedRow}
    (run : rosterOriginal b q = some (p,[s]))
    (root : readUniqueRootOriginal b q = some (s,row))
    (noRequirement : row.declaration.requirements = []) :
    runOriginal b q = some (.noWrittenWhere s) := by
  simp [runOriginal,run,root,noRequirement]

theorem a_literal_demand_with_no_child_head_skips_the_actual_head_read
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {s : Seat} {row : S3.TypedRow}
    {cl : GeneralDeclarations.Clause} {out : GeneralDeclarations.Equation}
    (run : rosterOriginal b q = some (p,[s]))
    (root : readUniqueRootOriginal b q = some (s,row))
    (req : row.declaration.requirements = [cl])
    (arg : cl.arguments = [.var (key s.implOwner)])
    (stamp : cl.outputs = [out])
    (noHeads : collectChildHeads p.declarations cl.role = []) :
    runOriginal b q = some (.noChildHead ⟨q,s,cl.role,key s.implOwner,itemType q,cl.id,out.id⟩) := by
  simp [runOriginal,run,root,req,arg,stamp,noHeads]

def checkOriginalTrace (b : ByteArray) (q : Nat) (claim : Trace) : Bool :=
  runOriginal b q == some claim

theorem checking_original_trace_requires_exact_computed_head_and_order
    {b : ByteArray} {q : Nat} {claim : Trace} :
    checkOriginalTrace b q claim = true ↔ runOriginal b q = some claim := by
  simp [checkOriginalTrace]

theorem checking_original_trace_rejects_a_different_report
    {b : ByteArray} {q : Nat} {observed claimed : Trace}
    (ran : runOriginal b q = some observed) (different : claimed ≠ observed) :
    checkOriginalTrace b q claimed = false := by
  simp [checkOriginalTrace,ran,different.symm]

theorem ordinary_comparison_uses_only_the_expected_nominal_constructor
    (outer : OuterRead) (want : ExpectedHead) :
    compareOuter outer want = true ↔
      ∃ (i k q : Nat), outer = .named i k q ∧ want = .rigid k := by
  cases outer <;> cases want <;> simp [compareOuter]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
