import Yulang.I144FamilyFrontControlsC693
import Yulang.I144PositiveSearchControlsC694
import Yulang.I144MixedGroundControlsC694
import Yulang.I144ArrowMeetBoundaryC694
import Yulang.I144AliasBoundaryC692
import Yulang.I144ActualGapC690

/-! Independent checks on the resolved AST and the actual C694/C693 returns. -/
namespace Yulang.SupervisorAuditC694

open I141.C675 (Resolved)
open I142.C677 (Input Declarative)
open I144
open I144.C690.Fragment (Program F test)
open I144.C690.Interface (Typed Valuation Admissible)
open I144.C693
open I144.C694
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding Typing)
open I143.C679.LetEta (pure comp_refl)

def ground (i : Input 1) : Program 1 1 := .ground i

/-- The latest frozen shortcut can reject only inputs with no declarative result.
It needs neither membership in the fragment nor the admissibility premise. -/
theorem frozen_rejects_sound (i : Input s) (probe : Unit → Option (Positive i))
    (h : (frozenGround (n := n) i probe).rejects = true) :
    ∀ v out, ¬ Typed (.ground (n := n) i) v out :=
  GroundSchema.rejects_safe _ _ h

def union := C690.Controls.unionFixture

example : Admissible (ground union) := I143.C689.MinimalUnionCounterexample.well_kind
example : ¬ F (ground union) := by decide
example : Declarative union I143.C689.MinimalUnionCounterexample.witness :=
  I143.C689.MinimalUnionCounterexample.typed

-- Change the source callee of the echo arm from the continuation to unit.
def unitCallee : Input 1 := ⟨[C690.Controls.echoDecl], [],
  .handler .all 0 (.request 0 (.lit .bool)) (.var 0) (.app (.lit .unit) (.var 0))⟩

example : F (ground unitCallee) := by decide

def frozenView (i : Input 1) := frozenGround (n := 1) i (fun _ => none)

#guard I143.C689.MinimalUnionCounterexample.rejected union
#guard !(frozenView union).rejects && (frozenView union).plans.isEmpty
#guard !(Structural.candidate (ground union)).rejects
#guard !(frozenView C690.Controls.ordinaryFixture).rejects
#guard !(frozenView C690.Controls.echo).rejects
#guard (frozenView unitCallee).rejects

def polyId : Input 1 := ⟨[], [],
  .letE (.lam (.var 0))
    (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)))⟩

def variant : Input 1 := ⟨[], [], .variant 8 (.lit .bool)⟩

-- The C683 record presence observation needs only two closed construction spines.
def recordChoice : Input 1 := ⟨[], [], .lam
  (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord)⟩

def duplicateField : Input 1 := ⟨[], [],
  .field 7 (.record 7 (.lit .bool) (.record 7 (.lit .int) .emptyRecord))⟩

def escapingEcho : Input 1 := ⟨[C690.Controls.echoDecl], [],
  .handler .all 0 (.request 0 (.lit .bool)) (.lam (.lit .unit)) (.var 1)⟩

def etaEscapingEcho : Input 1 := ⟨[C690.Controls.echoDecl], [],
  .handler .all 0 (.request 0 (.lit .bool)) (.lam (.lit .unit)) (.lam (.app (.var 2) (.var 0)))⟩

example : F (ground etaEscapingEcho) := by decide
example : F (ground recordChoice) := by decide
example : ¬ F (ground duplicateField) := by decide
example : ¬ F (ground escapingEcho) := by decide

/-- The record branch produces a union even when both source record spines
are closed and F admits the whole lambda. -/
theorem record_choice_typed : ∃ out, Declarative recordChoice out := by
  let boolean : Computation := pure (.base .bool)
  let empty : Computation := pure Common.exactEmpty
  let withField : Computation := pure (Common.model.record 7 boolean.1 empty.1)
  let joined : Computation := (.union withField.1 empty.1, Common.rowEmpty)
  let env : List (Binding 1) := [.mono boolean]
  have cond : Typing [] env (.var 0) boolean := .var rfl (.mono (comp_refl _))
  have nil : Typing [] env .emptyRecord empty := .emptyRecord (comp_refl _)
  have field : Typing [] env (.record 7 (.lit .bool) .emptyRecord) withField :=
    .record (.lit (comp_refl boolean)) nil Common.exactEmpty_below_width
      ⟨Common.subtype_refl _, fun _ h => h.elim id id⟩
  have body : Typing [] env (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord) joined :=
    .branch cond field nil ⟨Common.subtype_refl _, fun _ h => h.elim id (fun q => q.elim id id)⟩
  exact ⟨_, .lam (a := boolean) body (comp_refl _)⟩

/-- The actual Mixed return covers the record union even independently of
the cost of evaluating the fallback path in the interpreter. -/
theorem record_choice_has_plan :
    ∃ a ∈ (Mixed.run 4 50 (ground recordChoice)).plans,
      ∀ v out, Typed (ground recordChoice) v out ↔ a.Up v out := by
  obtain ⟨out, typed⟩ := record_choice_typed
  exact Mixed.actual_principal 4 50 recordChoice (by decide) (by decide) ⟨(), out, typed⟩

/-- One actual Mixed plan covers both captured-let uses at every captured row.
The two uses carry the distinct local operation rows in the witness. -/
theorem both_plan_covers_captures :
    ∃ a ∈ (Mixed.run 4 50 (ground C690.Controls.both)).plans,
      ∀ cap, a.Up () (I143.C689.CapturedBatch.witnessed cap [false, true]) := by
  obtain ⟨a, found, models⟩ := Mixed.actual_principal (n := 1) 4 50 C690.Controls.both
    (by decide) (by decide) ⟨(), _, I143.C689.CapturedBatch.all_uses Common.rowEmpty [false, true]⟩
  exact ⟨a, found, fun cap => (models () _).mp (I143.C689.CapturedBatch.all_uses cap [false, true])⟩

def resultRow (i : Input 1) : Bool × Bool × Bool × Nat × Bool :=
  let v := Mixed.run 4 50 (ground i)
  (test (ground i), GroundSchema.Plus.supported i, Mixed.supported i,
    v.plans.length, v.rejects)

def controls : List (String × Input 1) := [
  ("let id", polyId),
  ("field", C690.Controls.field),
  ("record choice", recordChoice),
  ("variant", variant),
  ("echo", C690.Controls.echo),
  ("echo, unit callee", unitCallee),
  ("send grounded to bool | int", union),
  ("send grounded to bool", C690.Controls.ordinaryFixture),
  ("both", C690.Controls.both),
  ("one", C690.Controls.one),
  ("strip", C690.Controls.strip),
  ("strip2", C690.Controls.strip2),
  ("branch projections", C690.Controls.branchPair),
  ("raw payload and resumption", Mixed.Controls.raw),
  ("invariant pair handler", RepresentativeObstruction.input),
  ("duplicate record label", duplicateField)]

/-- The scheme interface alone admits the graph of any input's typing
judgment. The real compiler has structure beyond this bound on the interface. -/
def judgmentScheme (i : Program s n) : C691.Scheme i where
  Params v := {out : Computation // Typed i v out}
  instantiate _ x := x.val
  sound _ x := x.property

/-- Testing a row inclusion on the full semantic witness domain can test
an arbitrary proposition. -/
theorem semantic_row_check (p : Prop) :
    Common.rowLe (fun _ => p) Common.rowEmpty ↔ ¬ p :=
  ⟨fun included yes => included (0, []) yes, fun no _ yes => no yes⟩

def impossibleFamily : Program 1 1 := .family GenericFamily.Controls.negativeFamily

/-- One actual guarded plan can have an empty denotation at every valuation. -/
theorem impossible_family_returns_plan :
    ∃ a ∈ (GenericFamily.run impossibleFamily).plans, ∀ v out, ¬ a.Up v out := by
  obtain ⟨a, found, models⟩ := GenericFamily.actual_all_family_principal _
    GenericFamily.Controls.negativeFamily_inside
  exact ⟨a, found, fun v out covers =>
    GenericFamily.Controls.negativeFamily_no_model v out ((models v out).mpr covers)⟩

#guard (GenericFamily.run impossibleFamily).plans.length == 1
#guard !(GenericFamily.run impossibleFamily).rejects
#guard (GenericFamily.run (Program.family (s := 1) C690.Controls.send)).plans.length == 1

example : F RepresentativeObstruction.program := RepresentativeObstruction.inside
example : Admissible RepresentativeObstruction.program := ⟨rfl, by decide⟩
example : ∃ out, Declarative RepresentativeObstruction.input out := RepresentativeObstruction.typed
example : Mixed.supported RepresentativeObstruction.input = false := RepresentativeObstruction.unsupported

#print axioms frozen_rejects_sound
#print axioms impossible_family_returns_plan
#print axioms semantic_row_check
#print axioms record_choice_typed
#print axioms record_choice_has_plan
#print axioms both_plan_covers_captures

end Yulang.SupervisorAuditC694

open Yulang.SupervisorAuditC694 Yulang.I144.C693 Yulang.I144.C694 in
def main (args : List String) : IO Unit := do
  for (name, i) in controls do
    if args.contains "--support" then
      IO.println s!"{name}: {repr (Yulang.I144.C690.Fragment.test (ground i),
        GroundSchema.Plus.supported i, Mixed.supported i)}"
    if args.contains name then
      IO.println s!"{name}: {repr (resultRow i)}"
