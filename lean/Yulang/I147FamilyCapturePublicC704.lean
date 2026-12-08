import Yulang.I147FamilyCaptureModelsC704
import Yulang.I147CertifiedScalarBoundaryC704

/-! The readback is built from actually decoded use trees and
declaration identities. Every source escape gets its own value/row
slot; no expected return type, center assignment or solver success is
an argument to this checker. -/
namespace Yulang.I147.C704.FamilyBoundary

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared (Name Readback checked checked_contract decode)
open Yulang.I146.C698.Shared.Assembly (Port Draft Centers)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C701.FamilyData (existing_rename rename_code_slots)
open Yulang.I146.C701.Send (Sites)
open Yulang.I146.C702.Records.Policy.Trees (count)
open Yulang.I146.C702.Records.UseModel (Tree Args model)
open Yulang.I146.C703
open Common (rowEmpty)
open Yulang.I145.C697.Emitter (join_empty_right join_empty_left)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

abbrev Raw (n : Nat) := Yulang.I145.C697.Named.Slot (Port n)
def lift : Raw n → Name (Port n)
  | .parameter x => .param x
  | .operation key => .operation key

def envOf (ρ : Port n → Computation) : Raw n → Computation := decode 1 ρ ∘ lift

def Mode.bodyTy (m : Mode) (t : TyTerm α) : TyTerm α :=
  match m with
  | .id => t
  | .record k => .record k t .exactEmpty

def useTy (m : Mode) (j : Nat) : Tree → TyTerm (Raw n)
  | .value =>
    let name : Raw n := .parameter (.site j)
    .arrow (.var name) (.var name) (m.bodyTy (.var name)) (.var name)
  | .call b => m.bodyTy (.base b)
  | .pair a b => .pair (useTy m j a) (useTy m (j+count a) b)

theorem Mode.body_is_the_public_value_with_its_actual_row
    (m : Mode) (v : Fin n → Common.Ty) (arg : Computation) :
    m.body (table := table) v arg =
      ((m.bodyTy (TyTerm.var () : TyTerm Unit)).eval Common.model (fun _ => arg),arg.2) := by
  cases m with
  | id => rfl
  | record tag =>
    change (Common.record tag arg.1 Common.model.exactEmpty,Common.rowJoin arg.2 rowEmpty) =
      (Common.record tag arg.1 Common.model.exactEmpty,arg.2)
    exact Prod.ext rfl (join_empty_right _)

theorem Mode.read_body_ty_matches_the_actual_value
    (m : Mode) (v : Fin n → Common.Ty) (t : TyTerm α) (ρ : α → Computation) (r : Common.Row) :
    (m.bodyTy t).eval Common.model ρ = (m.body (table := table) v (t.eval Common.model ρ,r)).1 := by
  rw [m.body_is_the_public_value_with_its_actual_row]
  cases m <;> rfl

theorem tree_model_is_pure_and_has_the_fresh_use_value
    (m : Mode) (v : Fin n → Common.Ty) (t : Tree) (j : Nat) (env : Port n → Computation) :
    model (m.body (table := table) v) (Capture.actualArguments 1 (fun i => env (.site i)) j t) =
      ((useTy m j t).eval Common.model (envOf env),rowEmpty) := by
  induction t generalizing j with
  | value =>
    change fnValue (env (.site j)) (m.body (table := table) v (env (.site j))) rowEmpty =
      ((useTy m j .value).eval Common.model (envOf env),rowEmpty)
    rw [m.body_is_the_public_value_with_its_actual_row]
    cases m <;> rfl
  | call b =>
    change m.body (table := table) v (Yulang.I143.C679.LetEta.pure (.base b)) =
      ((useTy m j (.call b)).eval Common.model (envOf env),rowEmpty)
    rw [m.body_is_the_public_value_with_its_actual_row]
    cases m <;> rfl
  | pair a b A B =>
    change productComp
      (model (m.body (table := table) v) (Capture.actualArguments 1 (fun i => env (.site i)) j a))
      (model (m.body (table := table) v) (Capture.actualArguments 1 (fun i => env (.site i)) (j+1*count a) b)) = _
    rw [Nat.one_mul,A,B]
    change (Common.pair _ _,Common.rowJoin rowEmpty rowEmpty) = (_,rowEmpty)
    rw [join_empty_left]
    rfl

def rawCode (m : Mode) (t : Tree) (p : Sites table) : CompTerm (Raw n) :=
  let c := TyTerm.var (.parameter (.center p.ref.center))
  .pure (.arrow c .empty (.pair (useTy m 0 t) c) (.var (.operation p.ref.declaration)))

def draft (m : Mode) (t : Tree) (p : Sites table) : Draft n := ⟨[],(rawCode m t p).rename lift⟩

theorem real_draft_reads_the_independent_models
    (m : Mode) (t : Tree) (p : Sites table) (v : Fin n → Common.Ty)
    (env : Port n → Computation) (fit : Centers v env) :
    (draft m t p).code.eval Common.model (decode 1 env) =
      fnValue (bound p v)
        (productComp (model (m.body (table := table) v) (Capture.actualArguments 1 (fun j => env (.site j)) 0 t))
          (sent p v)) rowEmpty := by
  change ((rawCode m t p).rename lift).eval Common.model (decode 1 env) = _
  rw [CompTerm.eval_rename]
  rw [tree_model_is_pure_and_has_the_fresh_use_value]
  change fnValue ((env (.center p.ref.center)).1,rowEmpty)
    (Common.pair ((useTy m 0 t).eval Common.model (envOf env)) (env (.center p.ref.center)).1,
      (CommonSignedRows.commonAlgebra 1).head p.ref.declaration) rowEmpty = _
  rw [fit]
  have empty := join_empty_left ((CommonSignedRows.commonAlgebra 1).head p.ref.declaration)
  exact congrArg (fun r : Common.Row =>
    fnValue ((v p.ref.center),rowEmpty)
      (Common.pair ((useTy m 0 t).eval Common.model (envOf env)) (v p.ref.center),r) rowEmpty) empty.symm

theorem Mode.body_is_existing (m : Mode) (t : TyTerm α) (fit : Existing t) : Existing (m.bodyTy t) := by
  cases m with
  | id => exact fit
  | record k => exact .record k fit .empty

theorem use_tree_has_a_printable_type (m : Mode) (t : Tree) (j : Nat) :
    Existing (useTy (n := n) m j t) := by
  induction t generalizing j with
  | value => exact .arrow _ _ (.var _) (m.body_is_existing _ (.var _))
  | call b => exact m.body_is_existing _ (.base b)
  | pair l r L R => exact .pair (L j) (R (j+count l))

theorem the_readback_is_checked_without_inventing_capture_permissions
    (m : Mode) (t : Tree) (p : Sites table) :
    ∃ r : Readback (Port n), checked (draft m t p).allowed (draft m t p).code = some r := by
  have typed : Existing (rawCode m t p).ty := .arrow _ _ (.var _) (.pair (use_tree_has_a_printable_type m t 0) (.var _))
  apply checked_total_given_surface _ _ (existing_rename _ lift typed)
  intro key used
  change Name.visible key ∈ codeSlots ((rawCode m t p).rename lift) at used
  rw [rename_code_slots] at used
  obtain ⟨x,_,clash⟩ := List.mem_map.mp used
  cases x <;> cases clash

theorem actual_readback_exact
    (m : Mode) (t : Tree) (p : Sites table) (r : Readback (Port n))
    (ran : checked (draft m t p).allowed (draft m t p).code = some r)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) (m.input t p)) v out ↔
      ∃ env, Centers v env ∧ r.Up 1 env out := by
  have lens := (checked_contract _ _ _ ran).2.2
  rw [entire_source_lambda_has_an_independent_public_model]
  constructor
  · rintro ⟨w,above⟩
    obtain ⟨f,read⟩ := Capture.every_ordinary_escape_instantiation_is_representable 1 (by decide) w 0
    let env := putCenters v (fun port : Port n => match port with
      | .site j => f j
      | _ => (.bottom,rowEmpty))
    have fit : Centers v env := centers_restored v _
    refine ⟨env,fit,(lens 1 env out).mpr ?_⟩
    rw [real_draft_reads_the_independent_models m t p v env fit]
    change Comp.le Common.model (fnValue (bound p v)
      (productComp (model (m.body (table := table) v) (Capture.actualArguments 1 f 0 t)) (sent p v)) rowEmpty) out
    simpa only [read] using above
  · rintro ⟨env,fit,found⟩
    have upper := (lens 1 env out).mp found
    rw [real_draft_reads_the_independent_models m t p v env fit] at upper
    exact ⟨Capture.actualArguments 1 (fun j => env (.site j)) 0 t,upper⟩

end Yulang.I147.C704.FamilyBoundary
