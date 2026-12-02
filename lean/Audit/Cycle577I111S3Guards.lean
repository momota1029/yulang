import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.AuditGuards577
open SurfaceA1Goal570.Positive Seed577 Boundary577
open GD1FixedGoal557 (verifyPositive558)

private def badWhere : WhereSeed := { originalWhere with clauseSpan := ⟨270,287⟩ }
private def changedWhere : Stage := { originalStage with whereSeeds := [badWhere] }

/-- Same bundle, flags and raw rows, but a moved original where is not exact. -/
theorem where_address_cannot_shift_with_same_checked_table :
    ¬ ExactStage seedFile 10 seedCall typedPrefix changedWhere := by
  intro h
  have actual := (h.exactWhereSeeds badWhere).mp (by exact List.mem_cons_self)
  have written := (actual_where_seeds badWhere).mpr actual
  have he : badWhere = originalWhere := List.mem_singleton.mp written
  exact (by decide : badWhere ≠ originalWhere) he

private def forgedEquation : RawEquationSeed :=
  ⟨2,RecRhsRow 9 Positive575.writtenLoop,.recursiveRhs 8⟩

private def changedEquationTag : Stage :=
  { originalStage with equationSeeds := originalStage.equationSeeds.take 2 ++ [forgedEquation] }

/-- The entire equation list is unchanged, so address equality alone
would pass. The independent source-rule evidence rejects the new tag. -/
theorem same_actual_equations_are_not_enough_for_a_forged_tag :
    (changedEquationTag.equationSeeds.map (fun a => (a.row,a.ordinal)) =
      typedPrefix.equations.zipIdx) ∧
      ¬ ExactStage seedFile 10 seedCall typedPrefix changedEquationTag := by
  refine ⟨rfl,?_⟩
  intro h
  have m : forgedEquation ∈ changedEquationTag.equationSeeds :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨_,r,hr,_⟩ := h.exactEquationSources forgedEquation m
  change some (.implementation seedImpl3 : Statement) = some (.recursive r) at hr
  cases Option.some.inj hr

private def badFlag : RegistryReceipt :=
  ⟨6,a2,seedImpl2.rhs,seedImpl2.prereq,false⟩

private def changedFlag : Stage :=
  { originalStage with registry := originalReceipts.take 2 ++ [badFlag] ++ originalReceipts.drop 3 }

theorem a_genuine_positive_flag_cannot_be_silently_suppressed :
    ¬ ExactStage seedFile 10 seedCall typedPrefix changedFlag := by
  intro h
  have flag := h.exactCertificateFlags 2 badFlag (by rfl)
  change false = verifyPositive558 originalBundle a2 (canonicalWire 2 a2) at flag
  rw [show verifyPositive558 originalBundle a2 (canonicalWire 2 a2) = true from
    actual_certificates.2.2.1] at flag
  cases flag

private def firstReceipt := originalStage.registry[0]'(by decide)

private def changedSecondSlot : Stage :=
  { originalStage with registry := [firstReceipt,firstReceipt] ++ originalReceipts.drop 2 }

/-- Keeping size and repeated declaration text is not a substitute for
keeping distinct original source identities. -/
theorem same_length_does_not_justify_reusing_the_first_slot :
    changedSecondSlot.registry.length = originalStage.registry.length ∧
      ¬ ExactStage seedFile 10 seedCall typedPrefix changedSecondSlot := by
  refine ⟨rfl,?_⟩
  intro hs
  obtain ⟨d,lookup,_,_⟩ := hs.exactRegistry 1 firstReceipt (by rfl)
  change some (seedImpl1,4) = some (d,3) at lookup
  have eq : (4 : Nat) = 3 := congrArg Prod.snd (Option.some.inj lookup)
  omega

private def extraFallback : GeneralSourceMetadataRows291.Source :=
  { originalBundle.declared with fallback := .identityEmptyLayout }

private def fallbackBundle : GeneralSourceMetadataBundle291.SourceBundle :=
  { originalBundle with declared := extraFallback, snapshot := extraFallback }

private def changedFallback : Stage := { originalStage with bundle := fallbackBundle }

/-- A fallback can leave a real positive declaration's old checker
accepting, while fabricating constructor availability at other keys.
The original static metadata cannot acquire that default. -/
theorem an_unwritten_constructor_default_is_not_original_metadata :
    verifyPositive558 fallbackBundle a2 (canonicalWire 2 a2) = true ∧
      ¬ ExactStage seedFile 10 seedCall typedPrefix changedFallback := by
  refine ⟨by decide +kernel,?_⟩
  intro h
  have e := h.metadata.noConstructorDefault
  change GeneralSourceMetadataRows291.DefaultCode.identityEmptyLayout = .absent at e
  cases e

#print axioms where_address_cannot_shift_with_same_checked_table
#print axioms same_actual_equations_are_not_enough_for_a_forged_tag
#print axioms a_genuine_positive_flag_cannot_be_silently_suppressed
#print axioms same_length_does_not_justify_reusing_the_first_slot
#print axioms an_unwritten_constructor_default_is_not_original_metadata

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.AuditGuards577
