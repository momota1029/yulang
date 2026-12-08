import Yulang.I146GroundCheckedAllModelsC699

/-! Contrasts beyond the original named controls: nested distinct heads
at three scope coordinates, and a typed self-dependent local application
which the current higher-order closure must not guess a type for. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Controls (echoDecl)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port)
open Yulang.I146.C699.Local (correlatedDisplay stillDependent still_no_unguarded_self_call u)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Emitter (join_empty_left join_empty_right)

def fixedOuter : Declaration Empty := ⟨0,99,[],.base .unit,.base .unit⟩

def nestedHeads : Input 3 :=
  ⟨[echoDecl,fixedOuter],[],.handler (.only [99]) 1
    (.pair (.handler (.only [31]) 0 (.request 0 (.lit .bool))
        (.var 0) (.app (.var 1) (.var 0)))
      (.request 1 (.lit .unit))) (.fst (.var 0)) (.lit .bool)⟩

def deniedOuter : Input 3 :=
  ⟨[echoDecl,fixedOuter],[],.handler (.only [31]) 1
    (.pair (.handler (.only [31]) 0 (.request 0 (.lit .bool))
        (.var 0) (.app (.var 1) (.var 0)))
      (.request 1 (.lit .unit))) (.fst (.var 0)) (.lit .bool)⟩

def expectedNested : Draft 0 :=
  ⟨[],⟨.base .bool,.join (.var (.operation 31)) (.join .empty .empty)⟩⟩

theorem nested_handler_generated :
    Yulang.I146.C698.Shared.Assembly.Ground.draft nestedHeads = some expectedNested := rfl

theorem nested_handler_checks_every_outcome (env : Port 0 → Computation) (out : Computation) :
    Declarative nestedHeads out ↔
      Comp.le Common.model (.base .bool,((CommonSignedRows.commonAlgebra 3).head 31)) out := by
  refine (authored_ground_draft_exact nestedHeads expectedNested nested_handler_generated env out).trans ?_
  let head : Common.Row := (CommonSignedRows.commonAlgebra 3).head 31
  change Comp.le Common.model (.base .bool,Common.rowJoin head (Common.rowJoin Common.rowEmpty Common.rowEmpty)) out ↔
    Comp.le Common.model (.base .bool,head) out
  rw [join_empty_left,join_empty_right head]

theorem wrong_permission_in_actual_source_unselected :
    correlatedDisplay (Program.ground (n := 0) deniedOuter) = none := rfl

theorem dependent_local_has_a_type :
    ∃ out, Declarative stillDependent out := by
  let f : Computation := (Comp.arrow Common.model u u,Common.rowEmpty)
  let bot : Computation := (.bottom,Common.rowEmpty)
  let lhs : Computation := (Comp.arrow Common.model bot u,Common.rowEmpty)
  let answer : Computation := (Comp.arrow Common.model f u,Common.rowEmpty)
  refine ⟨answer,?_⟩
  change Typing [] [] (.lam (.letE (.lam (.app (.var 0) (.var 0))) (.app (.var 1) (.lit .unit)))) answer
  have same : Comp.le Common.model (u.1,Common.rowJoin Common.rowEmpty u.2) u :=
    ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  refine .lam (a := f) (b := u) ?_ (comp_refl _)
  refine .letValue (a := lhs.1) rfl (.lam (a := bot) (b := u) ?_ (comp_refl _)) ?_
  · exact .app (a := bot) (b := u) (ef := Common.rowEmpty)
      (.var rfl (.mono ⟨Yulang.CommonEffectTypeNormalisation.bottom_subtype _,Common.rowLe_refl _⟩))
      (.var rfl (.mono (comp_refl _))) same
  · exact .app (a := u) (b := u) (ef := Common.rowEmpty)
      (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) same

theorem dependent_local_is_not_a_negative_result :
    (∃ out, Declarative stillDependent out) ∧
      correlatedDisplay (Program.ground (n := 1) stillDependent) = none :=
  ⟨dependent_local_has_a_type,still_no_unguarded_self_call⟩

#guard (correlatedDisplay (Program.ground (n := 0) nestedHeads)).isSome
#guard (correlatedDisplay (Program.ground (n := 0) deniedOuter)).isNone

end Yulang.I146.C699.Local.GroundScope
