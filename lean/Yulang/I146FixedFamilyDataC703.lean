import Yulang.I146FixedAndFormalClosureC703
import Yulang.I146MaskedActualHandoffC703

/-! Closed symbolic data may contribute an untouched raw operation
beside a callback result. Running the actual structural compiler
does not allocate or inspect any callback site for this data. -/
namespace Yulang.I146.C703.Masks.Fixed

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I145.C697.Emitter (join_empty_left)
open Yulang.I145.C696.Readback (typeSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared (Name decode)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR Piece flatten)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C703.Masks.Callback (HasPermission)
open Common (rowEmpty)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def dataNode : Expr table → Node n
  | .lit b => .pure (.base b)
  | .emptyRecord => .pure .exactEmpty
  | .request _ ref _ => ⟨.var (.param (.center ref.center)),.join .empty (.atom (.operation ref.declaration))⟩
  | .pair l r => (dataNode l).append .pair (dataNode r)
  | .variant t a => ⟨.variant t (dataNode a).value,(dataNode a).effects⟩

theorem closed_data_really_compiles_without_adding_any_call
    (e : Expr table) (env : List (Option (Node n))) (st : Build n) :
    compile table env e.ast st = some (dataNode e,st) := by
  induction e with
  | lit _ | emptyRecord => rfl
  | request op r found =>
    simp [Yulang.I146.C701.FamilyData.Expr.ast,compile,Node.pure,found,dataNode,bind,Option.pure_def]
  | pair l r L R =>
    simp [Yulang.I146.C701.FamilyData.Expr.ast,compile,L,R,dataNode,bind,Option.pure_def]
  | variant k a A =>
    simp [Yulang.I146.C701.FamilyData.Expr.ast,compile,A,dataNode,bind,Option.pure_def]

theorem closed_data_compilation_has_exact_centered_values_and_raw_rows
    (e : Expr table) (v : Fin n → Common.Ty) (env : Port n → Computation)
    (fit : Centers v env) :
    (dataNode e).eval 1 env = e.model v := by
  induction e with
  | lit _ | emptyRecord => rfl
  | request op r found =>
    change ((env (.center r.center)).1,Common.rowJoin rowEmpty ((CommonSignedRows.commonAlgebra 1).head r.declaration)) =
      Yulang.I143.C687.FixedSend.requested r.declaration (v r.center)
    rw [fit]
    change (v r.center, Common.rowJoin rowEmpty ((CommonSignedRows.commonAlgebra 1).head r.declaration)) = _
    exact Prod.ext rfl (join_empty_left _)
  | pair l r L R =>
    change productComp ((dataNode l).eval 1 env) ((dataNode r).eval 1 env) = _
    rw [L,R]
    rfl
  | variant k e ih =>
    change (Common.variant k ((dataNode e).eval 1 env).1,((dataNode e).eval 1 env).2) = _
    rw [ih]
    rfl

theorem partition_append (a b : List (Piece α)) :
    partition (a++b) = ((partition a).1++(partition b).1,(partition a).2++(partition b).2) := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,m⟩ := p
    cases k <;> simp [partition,ih]

theorem closed_family_data_contributes_only_the_fixed_pieces (e : Expr table) :
    partition (flatten (dataNode e).effects) = ([],flatten (dataNode e).effects) := by
  induction e with
  | lit _ | emptyRecord | request _ _ _ => rfl
  | pair l r L R =>
    change partition (flatten (dataNode l).effects ++ flatten (dataNode r).effects) = _
    rw [partition_append,L,R]
    rfl
  | variant _ _ A => exact A

theorem partitioning_a_list_of_formal_pieces_only_returns_formal_rows (xs : List (Entry α)) :
    partition (pieces xs) = (xs,[]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,mask⟩ := x
    change ((p,mask)::(partition (pieces xs)).1,(partition (pieces xs)).2) = _
    rw [ih]

theorem closed_data_value_can_be_printed_without_any_visible_head (e : Expr table) (ks : List Nat) :
    Existing (dataNode e).value ∧ HasPermission ks (typeSlots (dataNode e).value) := by
  induction e with
  | lit _ => exact ⟨.base _,fun _ h => by cases h⟩
  | emptyRecord => exact ⟨.empty,fun _ h => by cases h⟩
  | request _ _ _ =>
    refine ⟨.var _,fun _ h => ?_⟩
    cases List.mem_singleton.mp h
  | pair l r L R => exact ⟨.pair L.1 R.1,Masks.Callback.permits_append L.2 R.2⟩
  | variant tag a A => exact ⟨.variant tag A.1,A.2⟩

theorem closed_data_typing_is_independent_of_the_captured_caller
    (e : Expr table) (v : Fin n → Common.Ty) (Γ : List (Binding 1)) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) Γ e.ast.embed out ↔
      Comp.le Common.model (e.model v) out := by
  rw [← Yulang.I146.C702.Records.same_resolved_declared_signatures]
  let free : Nat → Computation := fun _ => (.bottom,rowEmpty)
  have exactAt := Capture.closed_family_data_has_its_ordinary_model_in_an_arbitrary_context e v free Γ out
  change _ ↔ _
  refine exactAt.trans ?_
  change (Yulang.I145.C697.Emitter.AllNeeds (Yulang.I145.C697.Emitter.decode v free) e.step.needs ∧
    Comp.le Common.model (e.step.code.eval Common.model (Yulang.I145.C697.Emitter.decode v free)) out) ↔ _
  rw [Yulang.I146.C701.FamilyData.named_eval_is_model]
  constructor
  · exact And.right
  · intro below
    refine ⟨?_ ,below⟩
    intro q seen
    rw [Yulang.I146.C701.FamilyData.needs_are_only_unit e q seen]
    exact Common.subtype_refl _

end Yulang.I146.C703.Masks.Fixed
