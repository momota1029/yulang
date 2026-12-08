import Yulang.I146RetainedTreeModelsC701

/-! The tree normal form is a specification of the ordinary walk's
allocated result slots, not a second entry or a recognizer at runtime. -/
namespace Yulang.I146.C701.TreeModel

open Core.PresenceGeneration (CompTerm RowTerm)
open CommonEffectRequestGeneration (Declarations Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Call base)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C699.Local.Higher (State Val ClosePolicy allocate)
open Yulang.I146.C699.Local (localArrow)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (Form classify authoredForms sourceUses)
open Yulang.I146.C701.Walk (scan materialize walk retainedCall)
open Yulang.I144.C690.FamilySemantics (productComp)

def Arg.code : Arg → Code n
  | .root => .var binder
  | .lit b => .pure (.base b)

def Arg.form : Arg → Form
  | .root => .bare
  | .lit _ => .independent

def site (j : Nat) : Code n := .var (.param (.site j))

def callCode (j : Nat) : Code n := ⟨(site j).ty,joined (.var binder) (site j).row⟩

def Tree.code (j : Nat) : Tree → Code n
  | .value a => a.code
  | .call _ => callCode j
  | .pair a b => data .pair (a.code j) (b.code (j+a.count))

def Tree.calls (j : Nat) : Tree → List (Call n)
  | .value _ => []
  | .call a => [⟨a.code,j⟩]
  | .pair a b => a.calls j ++ b.calls (j+a.count)

def Tree.forms : Tree → List Form
  | .value _ => []
  | .call a => [a.form]
  | .pair l r => l.forms ++ r.forms

def Tree.depth : Tree → Nat
  | .value _ => 1
  | .call _ => 2
  | .pair l r => 1+max l.depth r.depth

def Tree.extend (t : Tree) (st : State n) : State n :=
  {st with internal := {st.internal with
    next := st.internal.next+t.count, calls := st.internal.calls ++ t.calls st.internal.next}}

theorem classify_arg (a : Arg) : classify (a.code (n := n)) = some a.form := by
  cases a <;> rfl

theorem forms_are_generated_from_code (t : Tree) (k : Nat) :
    authoredForms (t.calls k : List (Call n)) = some t.forms := by
  induction t generalizing k with
  | value a => rfl
  | call a => simp [authoredForms,Tree.calls,Tree.forms,classify_arg]
  | pair l r il ir =>
    have L := il k
    have R := ir (k+l.count)
    unfold authoredForms at L R ⊢
    rw [Tree.calls,List.mapM_append,L,R]
    rfl

theorem form_tracks_bare (t : Tree) : t.forms.contains .bare = t.hasSelf := by
  induction t with
  | value a => rfl
  | call a => cases a <;> rfl
  | pair l r il ir =>
    rw [Tree.forms,List.contains_append,il,ir,Tree.hasSelf]

theorem extend_pair (l r : Tree) (st : State n) :
    r.extend (l.extend st) = (l.pair r).extend st := by
  simp only [Tree.extend,Tree.count,Tree.calls,Nat.add_assoc,List.append_assoc]

theorem materialize_code_succ (ds : Declarations Empty) (p : ClosePolicy n)
    (f : Nat) (c : Code n) (st : State n) :
    materialize ds p retainedCall (s := s) (f+1) (.code c) st = some (c,st) := rfl

theorem scan_arg (ds : Declarations Empty) (p : ClosePolicy n)
    (k : Nat) (a : Arg) (st : State n) (env : List (Val n s)) :
    scan ds p retainedCall (k+1) (.code (.var binder)::env) a.ast st = some (.code a.code,st) := by
  cases a <;> rfl

theorem retained_call_is_the_ordinary_step (a : Arg) (st : State n) :
    retainedCall (.var binder) a.code st = some (callCode st.internal.next,(Tree.call a).extend st) := by
  unfold retainedCall
  change (do
    let _ ← classify a.code
    _) = _
  rw [classify_arg]
  rfl

set_option maxHeartbeats 600000 in
theorem scan_tree (ds : Declarations Empty) (p : ClosePolicy n) (t : Tree)
    (fuel : Nat) (st : State n) (env : List (Val n s)) (room : t.depth ≤ fuel) :
    scan ds p retainedCall fuel (.code (.var binder)::env) t.ast st =
      some (.code (t.code st.internal.next), t.extend st) := by
  induction t generalizing fuel st with
  | value a =>
    cases fuel with
    | zero => exact False.elim (by simp [Tree.depth] at room)
    | succ k =>
      rw [Tree.ast,scan_arg]
      simp only [Tree.code,Tree.extend,Tree.count,Nat.add_zero,Tree.calls,List.append_nil]
  | call a =>
    cases fuel with
    | zero => exact False.elim (by simp [Tree.depth] at room)
    | succ j =>
      cases j with
      | zero => exact False.elim (by simp [Tree.depth] at room)
      | succ k =>
        rw [Tree.ast,scan]
        rw [show scan ds p retainedCall (k+1) (.code (.var binder)::env) (.var 0) st =
          some (.code (.var binder),st) from rfl]
        simp only [bind,Option.bind_some,scan_arg,materialize_code_succ,
          retained_call_is_the_ordinary_step,Option.pure_def,Tree.code]
  | pair l r il ir =>
    cases fuel with
    | zero => exact False.elim (by simp [Tree.depth] at room)
    | succ f =>
      have ml : l.depth ≤ f := Nat.le_trans (Nat.le_max_left l.depth r.depth) (by simp only [Tree.depth] at room; omega)
      have mr : r.depth ≤ f := Nat.le_trans (Nat.le_max_right l.depth r.depth) (by simp only [Tree.depth] at room; omega)
      have good : 0 < f := by
        have nz : 0 < l.depth := by cases l <;> simp only [Tree.depth] <;> omega
        omega
      obtain ⟨j,rfl⟩ : ∃ j, f = j+1 := ⟨f-1,by omega⟩
      rw [Tree.ast,scan]
      simp only [bind]
      rw [il _ st ml]
      simp only [Option.bind_some,materialize_code_succ]
      rw [ir _ (l.extend st) mr]
      simp only [Option.bind_some,materialize_code_succ,Option.pure_def]
      rw [extend_pair]
      rfl

end Yulang.I146.C701.TreeModel
