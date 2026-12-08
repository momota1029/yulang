import Yulang.I146RecordEscapeTreePublicC702
import Yulang.I146CompoundGuardScopeC702

/-! A local extension law and two cross-controls. The captured-identity
control checks actual publication/readback only; it is not a theorem
of exactness for all programs containing nested saved lambdas. -/
namespace Yulang.I146.C702.Cross

open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I146.C702.Records (afterWidth)
open Yulang.I146.C702.Records.Policy
open Yulang.I146.C702.Guard
open Yulang.I146.C702.Guard.Compound
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port)
abbrev GuardCode := Yulang.I146.C698.Shared.Assembly.Ground.Code

theorem compound_guard_preserves_every_successful_atomic_guard {c : GuardCode n} {a b : State n}
    (old : recordGuard c a = some b) : appendAll c a = some b := by
  unfold recordGuard at old
  split at old
  · rename_i bool
    obtain rfl := Option.some.inj old.symm
    have same := eqTy_sound c.ty (.base .bool) bool
    simp only [appendAll,same,Compound.collect,bind,Option.bind_some,Option.pure_def,List.append_nil]
  · split at old
    · rename_i _ j seen
      split at old
      · rename_i known
        obtain rfl := Option.some.inj old.symm
        simp only [appendAll,seen,Compound.collect,known,ite_true,bind,Option.bind_some,Option.pure_def]
      · cases old
    · cases old

def symbolicDeck : Table 1 := [⟨81,0⟩]

def namedIdentity : Resolved 1 := .lam (.var 0)

def capturedRecord : Resolved 1 :=
  .lam (.record 7 (.request 0 (.lit .unit))
    (.record 9 (.app (.var 1) (.var 0)) .emptyRecord))

def nestedCapturedControl : Resolved 1 :=
  .letE namedIdentity (.letE capturedRecord
    (.pair (.var 0) (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)))))

set_option maxHeartbeats 2500000 in
theorem nested_capture_crosses_the_actual_saved_formal_and_width_checks :
    visit symbolicDeck [] nestedCapturedControl 0 = none ∧
      (visitWith afterWidth symbolicDeck [] nestedCapturedControl 0).map
        (fun (r,last) => (r.needs.length,last)) = some (0,9) :=
  ⟨rfl,by decide +kernel⟩

set_option maxHeartbeats 2500000 in
theorem nested_captured_identity_reaches_the_shared_checker :
    (afterWidthReadback symbolicDeck nestedCapturedControl).isSome = true := rfl

def symbolicField : Expr symbolicDeck := .request 0 ⟨81,0⟩ rfl

def twoEscapesAndTwoApplications : Yulang.I146.C702.Records.UseModel.Tree :=
  .pair .value (.pair .value (.pair (.call .int) (.call .bool)))

theorem both_values_escape_but_own_separate_formals :
    let t := twoEscapesAndTwoApplications
    let e := Trees.initial 7 9 symbolicField t
    ∃ r : Readback (Port 1), afterWidthReadback symbolicDeck e = some r ∧
      (visitWith afterWidth symbolicDeck [] e 0).map (fun (_,j) => j) = some 5 := by
  obtain ⟨r,read,_⟩ := Trees.every_finite_symbolic_record_use_tree_has_one_exact_checked_return
    7 9 symbolicField twoEscapesAndTwoApplications
  refine ⟨r,read,?_⟩
  rw [Trees.actual_let_uses_exactly_one_saved_family_and_its_local_intervals]
  rfl

end Yulang.I146.C702.Cross
