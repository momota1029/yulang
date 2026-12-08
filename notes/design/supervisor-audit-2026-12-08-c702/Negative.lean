import Yulang.I146WideBoundaryControlsC700
import Yulang.I146MonomorphicArgumentCounterexampleC699
import Yulang.I146ActualSelfReadbackC701
import Yulang.I146JointLexicalWalkC701
import Yulang.I146PositiveRootTrialC701
import Yulang.I146SignedRootTrialC701
import Yulang.I146CompoundGuardWalkC702
import Yulang.I146OpenRecordClosureReadbackC702
import Yulang.I146RecordEscapePublicC702
import Yulang.I146HigherPayloadLayerC701

/-! I-146 の独立負例。公開読戻しの失敗と宣言的な型付け不能性を別々に検査する。 -/

namespace C702Audit

open Yulang
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding Expr Typing)
open I141.C675 (Resolved)
open I142.C677 (Declarative Input)
open I144.C690.Fragment (Program)
open I144.C690.LetComposition (Minimum)
open I144.C690.RecordComposition (Fields field_minimum)
open I145.C697.Arrow (fnValue)
open I146.C698.Shared.Assembly (auditedDisplay)
open I146.C699.Local.ClosedHigher (unifiedDisplay)
open I146.C700.Profile (dataFirst)
open I146.C700.Wide (call_needs_inclusion)
open I143.C679.PurePairLet (mono_var)
open Common (rowEmpty)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/-- A monomorphic context slot holds `Bool → Unit`. The two calls access it
    through the same record field. The second supplies an integer. -/
def monoFieldCalls : Input 1 :=
  let field : Resolved 1 := .field 7 (.record 7 (.var 0) .emptyRecord)
  ⟨[],[⟨.arrow (.base .bool) .empty (.base .unit) .empty,[]⟩],
    .pair (.app field (.lit .bool)) (.app field (.lit .int))⟩

/-- An unused closure contains an invalid call underneath a record projection. -/
def unusedBadClosure : Input 1 :=
  ⟨[],[],.lam (.letE
    (.lam (.field 8 (.record 8 (.app (.lit .bool) (.var 0)) .emptyRecord)))
    (.app (.var 1) (.lit .unit)))⟩

/-- Both branches require typing, including the branch that calls a unit literal. -/
def illTypedBranch : Input 1 :=
  ⟨[],[],.lam (.branch (.lit .bool)
    (.app (.var 0) (.lit .unit)) (.app (.lit .unit) (.lit .int)))⟩

/-- The projected monomorphic function requires Bool, so the Int call has no type. -/
theorem monoFieldCalls_untypable (out : Computation) : ¬ Declarative monoFieldCalls out := by
  let d : Computation := (.base .bool,rowEmpty)
  let r : Computation := (.base .unit,rowEmpty)
  let f := fnValue d r rowEmpty
  let Γ : List (Binding 1) := [.mono f]
  let e : Expr 1 := .field 7 (.record 7 (.var 0) .emptyRecord)
  change ¬ Typing [] Γ (.pair (.app e (.lit .bool)) (.app e (.lit .int))) out
  intro typed
  obtain ⟨_,right,_,bad,_⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
  -- The singleton record projects the same minimum as the monomorphic slot.
  let fs : Fields 1 := [(7,.var 0,f)]
  have entries : ∀ x ∈ fs, Minimum [] Γ x.2.1 x.2.2 := by
    intro x member
    have same : x = (7, .var 0, f) := List.mem_singleton.mp member
    subst x
    exact fun _ => mono_var (v := f) (i := 0) rfl
  have fieldMin : Minimum [] Γ e f := by
    intro o
    refine (field_minimum [] Γ 7 fs f rfl entries o).trans ?_
    constructor
    · intro below
      exact ⟨below.1, Common.rowEmpty_le _⟩
    · intro below
      refine ⟨below.1, ?_⟩
      intro point absent
      exact absent.elim False.elim False.elim
  have intMin : Minimum [] Γ (.lit .int) (.base .int,rowEmpty) :=
    fun o => Typing.lit_iff _ _ _ o
  -- Inverting the application demands Int <: Bool in every typing derivation.
  have impossible := (call_needs_inclusion fieldMin intMin right).mp bad
  cases (CommonRigidHeadInspection.base_iff _ _).mp impossible.1.1

/-- Declarative let typing checks even the unused closure's body. -/
theorem unusedBadClosure_untypable (out : Computation) : ¬ Declarative unusedBadClosure out :=
  I146.C700.NoType.invalid_sound _ _ rfl _ _

/-- Declarative branch typing requires the invalid branch to have a type. -/
theorem illTypedBranch_untypable (out : Computation) : ¬ Declarative illTypedBranch out :=
  I146.C700.NoType.invalid_sound _ _ rfl _ _

/-- The superseded C698 entry still emits a scheme for the new unused-closure
    probe, even though that probe has no declarative typing. -/
theorem oldCombinedEmitsUnusedBadClosure :
    ∃ rd, I146.C698.Shared.Assembly.combinedDisplay
      (Program.ground (n := 1) unusedBadClosure) = some rd :=
  ⟨_, rfl⟩

open I146.C699.Local.Monomorphic (bad invalidResult invalid_generated_outcome_has_no_type scalar)
open I146.C698.Shared (checked checked_contract decode)
open I146.C698.Shared.Assembly (auditedDraft)
open I143.C679.LetEta (comp_refl)

/-- The C698 closure-ledger entry still inlines the C699 monomorphic
    argument twice, emitting the same invalid draft as the C699 trial. -/
theorem oldAuditedDraftStillInlinesMonomorphicArgument :
    auditedDraft (Program.ground (n := 1) bad) = some invalidResult := rfl

/-- The old draft reaches the public checker and has an instance excluded
    by the independent declarative judgment. -/
theorem oldAuditedEmitsUntypableInstance :
    ∃ rd, auditedDisplay (Program.ground (n := 1) bad) = some rd ∧
      ∃ ρ out, rd.Up 1 ρ out ∧ ¬ Declarative bad out := by
  obtain ⟨rd, shown⟩ : ∃ rd, checked invalidResult.allowed invalidResult.code = some rd := ⟨_, rfl⟩
  let ρ : I146.C698.Shared.Assembly.Port 1 → Computation := fun _ => scalar .unit
  let out := invalidResult.code.eval Common.model (decode 1 ρ)
  refine ⟨rd, ?_, ρ, out, ?_, invalid_generated_outcome_has_no_type ρ⟩
  · simp [auditedDisplay, oldAuditedDraftStillInlinesMonomorphicArgument, shown]
  · exact ((checked_contract _ _ _ shown).2.2 _ _ _).mpr (comp_refl _)

open I146.C701.Walk (preview retainedDisplay retainedDraft)
open I146.C701.Covariant (positiveReadback positiveTrial)
open I146.C701.Signed.Higher (signedDraft signedReadback)

/-- The C701 retained-call traversal reconstructs the same invalid monomorphic
    draft, and its general preview exposes the unchecked instance. -/
theorem retainedPreviewEmitsUntypableInstance :
    ∃ rd, retainedDisplay bad = some rd ∧
      preview (Program.ground (n := 1) bad) = some rd ∧
      ∃ ρ out, rd.Up 1 ρ out ∧ ¬ Declarative bad out := by
  have built : retainedDraft (n := 1) bad = some invalidResult := rfl
  obtain ⟨rd, shown⟩ : ∃ rd, checked invalidResult.allowed invalidResult.code = some rd := ⟨_, rfl⟩
  have emitted : retainedDisplay bad = some rd := by simp [retainedDisplay, built, shown]
  have base : dataFirst (Program.ground (n := 1) bad) = none := rfl
  let ρ : I146.C698.Shared.Assembly.Port 1 → Computation := fun _ => scalar .unit
  let out := invalidResult.code.eval Common.model (decode 1 ρ)
  refine ⟨rd, emitted, ?_, ρ, out, ?_, invalid_generated_outcome_has_no_type ρ⟩
  · simp [preview, base, emitted]
  · exact ((checked_contract _ _ _ shown).2.2 _ _ _).mpr (comp_refl _)

private def strengthenedDomain : I146.C698.Shared.Assembly.Draft 1 :=
  match invalidResult.code.ty with
  | .arrow a ea b eb =>
    {invalidResult with code := {invalidResult.code with ty := .arrow (.inter (.var (.param .argument)) a) ea b eb}}
  | _ => invalidResult

/-- Any result that gives the inner monomorphic application the precise
    pair `(Int, Bool)` is excluded, regardless of the outer arrow domain. -/
private theorem badHasNoPreciseInnerPair (d result : Computation) (row immediate : Common.Row) :
    ¬ Declarative bad (fnValue d
      (Common.pair (Common.pair (.base .int) (.base .bool)) result.1,row) immediate) := by
  intro typed
  -- Invert the outer lambda and pair to isolate the monomorphic application.
  change Typing [] []
    (.lam (.pair (.app I146.C699.Local.Monomorphic.twice.embed
      I146.C699.Local.Monomorphic.ident.embed) (.app (.var 0) (.lit .unit)))) _ at typed
  obtain ⟨formal, value, body, widened⟩ := (Typing.lam_iff _ _ _ _).mp typed
  obtain ⟨left, right, leftTyped, _, below⟩ := (Typing.pair_iff _ _ _ _ _).mp body
  have returns := (I145.C697.Arrow.arrow_le _ _ _ _ _ _).mp widened
  have both := (Common.common_pair_iff _ _ _ _).mp
    (Common.subtype_trans below.1 returns.2.1.1)
  exact I146.C699.Local.Monomorphic.bad_left_cannot_match_pair
    [.mono formal] left leftTyped both.1

/-- The C701 positive and signed trials both reach the checker and emit
    the same untypable precise pair, even with an additional domain meet. -/
theorem positiveAndSignedEmitUntypableInstance :
    ∃ rd, positiveReadback bad = some rd ∧ signedReadback bad = some rd ∧
      ∃ ρ out, rd.Up 1 ρ out ∧ ¬ Declarative bad out := by
  have positive : positiveTrial (n := 1) bad = some strengthenedDomain := rfl
  have signed : signedDraft (n := 1) bad = some strengthenedDomain := rfl
  obtain ⟨rd, shown⟩ : ∃ rd, checked strengthenedDomain.allowed strengthenedDomain.code = some rd :=
    ⟨_, rfl⟩
  let ρ : I146.C698.Shared.Assembly.Port 1 → Computation := fun _ => scalar .unit
  let out := strengthenedDomain.code.eval Common.model (decode 1 ρ)
  refine ⟨rd, ?_, ?_, ρ, out, ?_, ?_⟩
  · simp [positiveReadback, positive, shown]
  · simp [signedReadback, signed, shown]
  · exact ((checked_contract _ _ _ shown).2.2 _ _ _).mpr (comp_refl _)
  · exact badHasNoPreciseInnerPair _ (ρ (.site 0)) _ _

#guard
  (unifiedDisplay (Program.ground (n := 1) bad)).isNone &&
  (dataFirst (Program.ground (n := 1) bad)).isNone &&
  (I146.C701.Joint.display (n := 1) bad).isNone &&
  (I146.C702.Guard.display (n := 1) bad).isNone &&
  (I146.C702.Guard.Compound.compoundDisplay (n := 1) bad).isNone

/-- The named current ordinary entries decline this input when no scheme is found. -/
def noCheckedOrdinary (i : Input 1) : Bool :=
  let p : Program 1 1 := .ground i
  (auditedDisplay p).isNone &&
  (unifiedDisplay p).isNone &&
  (dataFirst p).isNone &&
  (I146.C701.Walk.preview p).isNone &&
  (I146.C701.Walk.retainedDisplay (n := 1) i).isNone &&
  (I146.C701.Covariant.positiveReadback (n := 1) i).isNone &&
  (I146.C701.Signed.Higher.signedReadback (n := 1) i).isNone &&
  (I146.C701.Joint.display (n := 1) i).isNone &&
  (I146.C702.Guard.display (n := 1) i).isNone &&
  (I146.C702.Guard.Compound.compoundDisplay (n := 1) i).isNone

#guard noCheckedOrdinary monoFieldCalls
#guard noCheckedOrdinary unusedBadClosure
#guard noCheckedOrdinary illTypedBranch

/-- For a closed probe, the separate symbolic record readers receive the same AST. -/
def noCheckedSymbolic (body : Resolved 1) : Bool :=
  (I146.C698.Shared.Assembly.presentation (n := 1) [] body).isNone &&
  (I146.C702.Records.Open.repairedReadback (n := 1) [] body).isNone &&
  (I146.C702.Records.Policy.afterWidthReadback (n := 1) [] body).isNone

#guard noCheckedSymbolic unusedBadClosure.body
#guard noCheckedSymbolic illTypedBranch.body

private def advanceKnown (i : Input 1) : Yulang.I144.C690.Interface.Outcome (.ground (n := 1) i) :=
  I146.C700.Certified.advance I146.C701.Signed.Higher.knownSlices
    (.ground i) (I146.C700.Certified.prepare (.ground i))

#guard (advanceKnown unusedBadClosure).isRejected
#guard (advanceKnown illTypedBranch).isRejected
#guard (advanceKnown monoFieldCalls).results.isEmpty && !(advanceKnown monoFieldCalls).isRejected
#guard (advanceKnown bad).results.isEmpty && !(advanceKnown bad).isRejected

#print axioms monoFieldCalls_untypable
#print axioms unusedBadClosure_untypable
#print axioms illTypedBranch_untypable
#print axioms oldCombinedEmitsUnusedBadClosure
#print axioms oldAuditedEmitsUntypableInstance
#print axioms retainedPreviewEmitsUntypableInstance
#print axioms positiveAndSignedEmitUntypableInstance

end C702Audit
