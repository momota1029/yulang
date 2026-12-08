import Yulang.I145DataReadbackC697
import Yulang.I144GroundContrastC691
import Yulang.I145ExistingGroundReadbackC696

/-! Executed source controls for the same constructor traversal on a
declaration-free ground body. Closed record width is discharged
independently of the known field and original syntax. -/
namespace Yulang.I145.C697.Emitter.Data.Controls

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Typing)
open Yulang.I144
open Yulang.I142.C677 (Input Declarative)
open C690.LetComposition (Minimum)
open C690.Controls (one branchPair field)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty rowJoin)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def candidate (i : Input s) : Option (Code 0) := do
  if !(i.declarations.isEmpty && i.context.isEmpty) then none else
    let (result,_) ← visit ([] : Table 0) [] i.body 0
    dischargeWidths result

def boolCode : Code 0 := .pure (.base .bool)
def intCode : Code 0 := .pure (.base .int)
def constantFunction : Code 0 :=
  .pure (.arrow (.var (localName 0)) (.var (localName 0)) (.base .int) .empty)

theorem one_emits : candidate one = some constantFunction := rfl
theorem one_model (out : Computation) :
    Declarative one out ↔
    ∃ free : Nat → Computation, Comp.le Common.model
      (constantFunction.eval Common.model (decode Fin.elim0 free)) out := by
  change Typing [] [] (.lam (.lit .int) : Expr 1) out ↔ _
  have localRule a b : Typing [] ([.mono a]) (.lit .int : Expr 1) b ↔
      True ∧ Comp.le Common.model (pure (.base .int)) b :=
    (CommonEffectRecursiveSource.Typing.lit_iff _ _ _ _).trans ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [C690.BindingConstructors.lambda_scheme [] [] (.lit .int) (fun _ => True) (fun _ => pure (.base .int)) localRule]
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨fun _ => a,h⟩
  · rintro ⟨f,h⟩
    exact ⟨f 0,trivial,h⟩

theorem branch_emits : candidate branchPair = some intCode := rfl

theorem branch_min_at_int : Minimum [] [] branchPair.body.embed (pure (.base .int)) := by
  let g : Computation := pure (.base .bool)
  let i : Computation := pure (.base .int)
  let u : Computation := pure (.base .unit)
  have lg : Minimum [] ([] : List (CommonEffectRecursiveSource.Binding 1)) (.lit .bool) g :=
    fun out => CommonEffectRecursiveSource.Typing.lit_iff _ _ _ out
  have li : Minimum [] ([] : List (CommonEffectRecursiveSource.Binding 1)) (.lit .int) i :=
    fun out => CommonEffectRecursiveSource.Typing.lit_iff _ _ _ out
  have lu : Minimum [] ([] : List (CommonEffectRecursiveSource.Binding 1)) (.lit .unit) u :=
    fun out => CommonEffectRecursiveSource.Typing.lit_iff _ _ _ out
  have l := project_first [] [] _ i.1 g.1 (rowJoin i.2 g.2) (pair_minimum [] [] _ _ i g li lg)
  have r := project_second [] [] _ u.1 i.1 (rowJoin u.2 i.2) (pair_minimum [] [] _ _ u i lu li)
  intro out
  apply (branch_minimum [] [] _ _ _ g _ _ lg (Common.subtype_refl _) l r out).trans
  constructor
  · intro le
    exact ⟨(Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mp le.1 |>.1,Common.rowEmpty_le _⟩
  · intro le
    refine ⟨(Yulang.CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨le.1,le.1⟩,?_⟩
    intro p impossible
    exact impossible.elim False.elim (fun h => h.elim (fun t => t.elim False.elim False.elim)
      (fun t => t.elim False.elim False.elim))

theorem branch_model (out : Computation) :
    Declarative branchPair out ↔
    ∃ free : Nat → Computation, Comp.le Common.model (intCode.eval Common.model (decode Fin.elim0 free)) out :=
  (branch_min_at_int out).trans ⟨fun h => ⟨fun _ => pure .bottom,h⟩,fun ⟨_,h⟩ => h⟩

def closedRecordTy : Ty 0 :=
  .record 7 (.base .bool) (.record 8 (.base .int) .exactEmpty)

def components : C690.RecordComposition.Fields 1 :=
  [(7,.lit .bool,pure (.base .bool)),(8,.lit .int,pure (.base .int))]

theorem fields_inhabited (f) (h : f ∈ components) : Minimum [] [] f.2.1 f.2.2 := by
  simp [components] at h
  rcases h with rfl | rfl <;> intro out <;> exact CommonEffectRecursiveSource.Typing.lit_iff _ _ _ out

theorem eval_record_is_component (free : Nat → Computation) :
    ((CompTerm.pure closedRecordTy).eval Common.model (decode (n := 0) Fin.elim0 free)).1 =
      (C690.RecordComposition.computed components).1 :=
  rfl

theorem field_emits : candidate field = some boolCode := rfl

theorem field_model (out : Computation) :
    Declarative field out ↔
    ∃ free : Nat → Computation, Comp.le Common.model (boolCode.eval Common.model (decode Fin.elim0 free)) out := by
  have min := C690.RecordComposition.field_minimum [] [] 7 components (pure (.base .bool)) rfl fields_inhabited out
  refine min.trans ⟨fun below => ⟨fun _ => pure .bottom,below.1,Common.rowEmpty_le _⟩,?_⟩
  rintro ⟨_,below⟩
  refine ⟨below.1,?_⟩
  intro point no
  exact no.elim False.elim (fun h => h.elim False.elim False.elim)

def absent : Input 1 := {field with body := .field 93 (.record 7 (.lit .bool) (.record 8 (.lit .int) .emptyRecord))}

theorem changed_tag_defers : candidate absent = none := rfl
theorem changed_tag_has_no_type (out : Computation) : ¬ Declarative absent out :=
  C690.RecordComposition.missing_field_untypable [] [] 93 components rfl fields_inhabited out

def typedGround (i : Input 1) : C690.Fragment.Program 1 1 := .ground i

#guard (C695.FamilyHandoff.Joined (typedGround Yulang.I145.C696.Controls.badCallee)).rejects

theorem bad_callee_not_inferred (out : Computation) :
    ¬ Declarative Yulang.I145.C696.Controls.badCallee out :=
  Yulang.I145.C696.Readback.bad_callee_has_no_model out

end Yulang.I145.C697.Emitter.Data.Controls
