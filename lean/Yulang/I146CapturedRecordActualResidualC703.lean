import Yulang.I146CapturedRecordSourceScopeC703

/-! The authentic deferred and resumed source packets have the same
entire model set as the checked lexical record readback, including
each caller-centre assignment. The old grammar test is independent
of the successful inference, and is not a new exterior. -/
namespace Yulang.I146.C703.Capture.Scope

open Yulang.I145.C697.Emitter (Table)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Scheme)
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C695.FamilyHandoff (run start fixed_family authentic_models out_of_f_keeps)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Centers Port)
open Yulang.I146.C700.Certified (familyScheme family_scheme_exact)
open Yulang.I146.C702.Records.Policy (afterWidthReadback)
open Yulang.I146.C702.Records.UseModel (Tree)

variable {n : Nat} {table : Table n}

theorem source_distinct_capture_compares_with_the_real_resumed_family
    (fs : Spine table) (t : Tree) (known : OneCaptured fs)
    (separate : (tags fs).Nodup) (declared : consistent table = true) :
    let i := Yulang.I143.C689.SymbolicEntry.Input.mk table (program fs t)
    let p : Program 1 n := .family i
    ∃ (receipt : Receipt p) (r : Readback (Port n)) (scheme : Scheme p),
      start i = .deferred receipt.before ∧ run i = .resumed receipt ∧
      afterWidthReadback table (program fs t) = some r ∧
      scheme.Params = (Port n → CommonEffectRequestGeneration.Computation) ∧
      ∀ v out,
        (receipt.before.Holds v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) ∧
        (receipt.plan.Up v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) ∧
        (scheme.Up v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) := by
  let i := Yulang.I143.C689.SymbolicEntry.Input.mk table (program fs t)
  have source := (actual_old_source_membership_is_independent_of_any_type_result fs t known).mpr
    ⟨separate,declared⟩
  obtain ⟨receipt,ran,saved,_⟩ := fixed_family i source
  obtain ⟨r,got,all⟩ := arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return fs t known
  refine ⟨receipt,r,familyScheme i r all,saved,ran,got,rfl,fun v out => ?_⟩
  have before := (Yulang.I144.C690.Rejection.deferred_models receipt.before v out).trans (all v out)
  exact ⟨before,((authentic_models i receipt ran).2 v out).symm.trans before,
    (family_scheme_exact i r all v out).symm.trans (all v out)⟩

theorem source_duplicate_width_is_not_a_semantic_rejection
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) (duplicate : ¬ (tags fs).Nodup) :
    let i := Yulang.I143.C689.SymbolicEntry.Input.mk table (program fs t)
    run (s := 1) i = .kept (.deferred (.family i)) ∧
      ∃ r : Readback (Port n), afterWidthReadback table (program fs t) = some r := by
  let i := Yulang.I143.C689.SymbolicEntry.Input.mk table (program fs t)
  have outside : ¬ Yulang.I144.C690.Fragment.F (Program.family (s := 1) i) :=
    fun inside => duplicate ((actual_old_source_membership_is_independent_of_any_type_result fs t known).mp inside).1
  have refuse : Yulang.I144.C690.Fragment.test (Program.family (s := 1) i) = false :=
    Bool.eq_false_iff.mpr outside
  obtain ⟨r,found,_⟩ := arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return fs t known
  exact ⟨out_of_f_keeps i refuse,r,found⟩

end Yulang.I146.C703.Capture.Scope
