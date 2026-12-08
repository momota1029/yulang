import Yulang.I146BooleanBranchConstraintC699

/-! Independently characterize every result of the pending record
conditional. This identifies the exact premise a structural solver
must discharge; it is not an emitter or a fixture answer. -/
namespace Yulang.I146.C699.Local.ClosedHigher.BooleanProbe

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Declarative)
open Yulang.I145.C696.Controls (recordChoice)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I146.C699.Local.GroundScope (record_code_min)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty rowJoin)

def choiceAtRow (r : Common.Row) : Computation :=
  (.union yesRecord.1 emptyRecordValue.1,rowJoin r (rowJoin yesRecord.2 emptyRecordValue.2))

def withGuardRow (r : Common.Row) : Computation :=
  fnValue (.base .bool,r) (choiceAtRow r) rowEmpty

theorem concrete_guard_obligation (x out : Computation) :
    Typing (scopes := 1) [] [.mono x]
      (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord) out ↔
    Common.Subtype x.1 (.base .bool) ∧ Comp.le Common.model (choiceAtRow x.2) out := by
  let Γ : List (Binding 1) := [.mono x]
  have empty : Minimum [] Γ (.emptyRecord : Expr 1) emptyRecordValue :=
    fun out => Typing.emptyRecord_iff _ _ _
  have element : Minimum [] Γ (.lit .bool : Expr 1) condition :=
    fun out => Typing.lit_iff _ _ _ _
  have yes : Minimum [] Γ (.record 7 (.lit .bool) .emptyRecord) yesRecord :=
    record_code_min 7 element empty Common.exactEmpty_below_width
  have guard : Minimum [] Γ (.var 0) x := fun _ => mono_var (i := 0) (v := x) rfl
  exact symbolic_branch_all_outcomes guard yes empty out

theorem pending_record_has_exact_source_family (out : Computation) :
    Declarative recordChoice out ↔ ∃ r : Common.Row, Comp.le Common.model (withGuardRow r) out := by
  change Typing [] [] (.lam (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord)) out ↔ _
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨x,b,inside,arrow⟩
    obtain ⟨d,result⟩ := (concrete_guard_obligation x b).mp inside
    have below := (arrow_le (.base .bool,x.2) (choiceAtRow x.2) x b rowEmpty rowEmpty).mpr
      ⟨⟨d,Common.rowLe_refl _⟩,result,Common.rowLe_refl _⟩
    exact ⟨x.2,le_trans _ _ _ below arrow⟩
  · rintro ⟨r,arrow⟩
    refine ⟨(.base .bool,r),choiceAtRow r,(concrete_guard_obligation _ _).mpr ?_,arrow⟩
    exact ⟨Common.subtype_refl _,comp_refl _⟩

end Yulang.I146.C699.Local.ClosedHigher.BooleanProbe
