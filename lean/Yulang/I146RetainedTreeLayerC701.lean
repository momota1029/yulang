import Yulang.I146RetainedTreeSurfaceC701
import Yulang.I146ActualSelfReadbackC701

/-! Independently decidable membership for the self-call subfragment.
The same internal composition receives the actual residual; it does not
confuse a failure of a partial walk with a negative typing certificate. -/
namespace Yulang.I146.C701.TreeModel

open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Scheme Valuation Outcome)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Walk

def parseArg : Resolved s → Option Arg
  | .var 0 => some .root
  | .lit b => some (.lit b)
  | _ => none

def parseTree : Resolved s → Option Tree
  | .var 0 => some (.value .root)
  | .lit b => some (.value (.lit b))
  | .app (.var 0) a => (parseArg a).map .call
  | .pair a b => do return .pair (← parseTree a) (← parseTree b)
  | _ => none

theorem parse_arg_of_ast (a : Arg) : parseArg (a.ast (s := s)) = some a := by
  cases a <;> rfl

theorem parse_tree_of_ast (t : Tree) : parseTree (t.ast (s := s)) = some t := by
  induction t with
  | value a => cases a <;> rfl
  | call a => simp [Tree.ast,parseTree,parse_arg_of_ast]
  | pair l r il ir => simp [Tree.ast,parseTree,il,ir,bind,Option.pure_def]

theorem parsed_arg_ast (r : Resolved s) (a : Arg) (h : parseArg r = some a) :
    a.ast = r := by
  cases r with
  | var i =>
    cases i with
    | zero => exact congrArg Arg.ast (Option.some.inj h.symm)
    | succ j => cases h
  | lit b => exact congrArg Arg.ast (Option.some.inj h.symm)
  | _ => cases h

theorem parsed_tree_ast (r : Resolved s) (t : Tree) (h : parseTree r = some t) :
    t.ast = r := by
  induction r generalizing t with
  | var i =>
    cases i with
    | zero => exact congrArg Tree.ast (Option.some.inj h.symm)
    | succ j => cases h
  | lit b => exact congrArg Tree.ast (Option.some.inj h.symm)
  | app fn arg ihF ihA =>
    cases fn with
    | var i =>
      cases i with
      | zero =>
        simp only [parseTree,Option.map_eq_some_iff] at h
        obtain ⟨a,what,rfl⟩ := h
        exact congrArg (Resolved.app (.var 0)) (parsed_arg_ast arg a what)
      | succ _ => cases h
    | _ => cases h
  | pair l r il ir =>
    simp only [parseTree,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,L,b,R,rfl⟩ := h
    rw [Tree.ast,il a L,ir b R]
  | _ => cases h

def sourceTree (i : Input s) : Option Tree :=
  match i with
  | ⟨[],[],.lam body⟩ =>
    (parseTree body).filter Tree.hasSelf
  | _ => none

theorem source_tree_iff (i : Input s) (t : Tree) :
    sourceTree i = some t ↔ i = (t.input (s := s)) ∧ t.hasSelf = true := by
  constructor
  · intro H
    obtain ⟨ds,cs,body⟩ := i
    cases ds with
    | cons _ _ => cases H
    | nil =>
      cases cs with
      | cons _ _ => cases H
      | nil =>
        cases body with
        | lam b =>
          simp only [sourceTree,Option.filter_eq_some_iff] at H
          exact ⟨by rw [Tree.input,parsed_tree_ast b t H.1],H.2⟩
        | _ => cases H
  · rintro ⟨rfl,uses⟩
    simp [Tree.input,sourceTree,parse_tree_of_ast,uses]

def selfTest : Program s n → Bool
  | .ground i => (sourceTree i).isSome
  | .family _ => false

theorem source_tree_total_exact (i : Input s) (h : (sourceTree i).isSome = true) :
    ∃ r : Readback (Port n), retainedDisplay i = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨t,fromSource⟩ := Option.isSome_iff_exists.mp h
  have ⟨same,inside⟩ := (source_tree_iff i t).mp fromSource
  subst i
  exact actual_tree_readback_exact t inside

private def selfScheme : ∀ {s n} (i : Program s n), selfTest i = true → Scheme i
  | _,_,.ground i,inside =>
    match found : retainedDisplay i with
    | some r => groundScheme i r (by
        obtain ⟨q,yes,models⟩ := source_tree_total_exact i (show (sourceTree i).isSome = true from inside)
        have same := Option.some.inj (yes.symm.trans found)
        subst q
        exact models)
    | none => False.elim (by
        obtain ⟨_,yes,_⟩ := source_tree_total_exact i (show (sourceTree i).isSome = true from inside)
        rw [found] at yes
        cases yes)
  | _,_,.family _,outside => False.elim (by cases outside)

theorem self_scheme_exact (i : Program s n) (h : selfTest i = true)
    (v : Valuation i) (out : Computation) : Typed i v out ↔ (selfScheme i h).Up v out := by
  cases i with
  | family s => cases h
  | ground i =>
    obtain ⟨r,found,models⟩ := source_tree_total_exact (n := n) i (show (sourceTree i).isSome = true from h)
    simp only [selfScheme]
    split
    · rename_i candidate present
      have same := Option.some.inj (present.symm.trans found)
      subst candidate
      exact models out
    · rename_i missing
      rw [found] at missing
      cases missing

def treeLayer : Layer := ⟨selfTest,selfScheme,self_scheme_exact⟩

def dataAndSelf : Layer := combine dataLayer treeLayer

theorem actual_prepared_tree_result (i : Input s) (h : selfTest (Program.ground (n := n) i) = true) :
    ∃ a : Scheme (Program.ground (n := n) i),
      advance dataAndSelf (.ground i) (prepare (.ground i)) = .returned [a] ∧
      ∀ out, (original (Program.ground (n := n) i)).Holds () out ↔ a.Up () out := by
  have membership : dataAndSelf.test (Program.ground (n := n) i) = true := by
    change (dataLayer.test (Program.ground (n := n) i) || selfTest (Program.ground (n := n) i)) = true
    simp only [h,Bool.or_true]
  exact ⟨dataAndSelf.scheme _ membership,
    (task_support_makes_single_checked_result _ _ _ _ rfl membership).1,
    (task_support_makes_single_checked_result _ _ _ _ rfl membership).2 ()⟩

end Yulang.I146.C701.TreeModel
