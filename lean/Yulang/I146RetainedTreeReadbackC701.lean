import Yulang.I146RetainedTreeCodeC701
import Yulang.I146OrdinarySyntaxNamesC700

namespace Yulang.I146.C701.TreeModel

open Core.PresenceGeneration (Comp CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Draft Call base)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize)
open Yulang.I146.C699.Local (localArrow finMeet)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (Form sourceUses closeRoot sealedRoot sealed_root_matches rootCode substituteRoot)
open Yulang.I146.C701.Walk
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I145.C696.Readback (typeSlots rowSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.ReadbackTotal
open Common (rowEmpty)

theorem depth_le_size (t : Tree) : t.depth ≤ termSize (t.ast (s := s)) := by
  induction t with
  | value a => cases a <;> simp [Tree.depth,Tree.ast,Arg.ast,termSize]
  | call a => cases a <;> simp [Tree.depth,Tree.ast,Arg.ast,termSize]
  | pair l r il ir =>
    simp only [Tree.depth,Tree.ast,termSize]
    omega

theorem walk_uses_tree_code (t : Tree) :
    walk localArrow retainedCall (t.input (s := s)) =
      some (t.code (n := n) 0,⟨t.count,t.calls 0,[]⟩) := by
  have room : t.depth ≤ termSize (t.ast (s := s))*4+4 :=
    Nat.le_trans (depth_le_size (s := s) t) (by omega)
  unfold walk
  rw [show t.input = (⟨[],[],.lam t.ast⟩ : Yulang.I142.C677.Input s) from rfl]
  simp only
  change (do
    let (v,st) ← scan (n := n) (s := s) [] localArrow retainedCall (termSize (t.ast (s := s))*4+4)
      [.code (.var binder)] t.ast ⟨base,0,[],[],[]⟩
    let (code,done) ← materialize [] localArrow retainedCall (termSize (t.ast (s := s))*4+4) v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      some (code,done.internal) else none) = _
  rw [scan_tree [] localArrow t _ _ [] room]
  simp only [bind,Option.bind_some]
  rw [show (termSize (t.ast (s := s))*4+4) = (termSize (t.ast (s := s))*4+3)+1 from by omega,
    materialize_code_succ]
  simp [Tree.extend,base]

theorem runtime_compiles_sealed_tree (t : Tree) (self : t.hasSelf = true) :
    retainedDraft (t.input (s := s)) =
      some (⟨[],sealedRoot (t.calls 0) (t.code 0)⟩ : Draft n) := by
  simp only [retainedDraft,walk_uses_tree_code,bind,Option.bind_some,retainedFinish,
    forms_are_generated_from_code,form_tracks_bare,self,ite_true]

def siteValue (ρ : Port n → Computation) : Results := fun j => ρ (.site j)

theorem code_tree_matches (t : Tree) (s : Nat) (ρ : Port n → Computation) (x : Computation) (k : Nat) :
    valCode s (root ρ x) (t.code k) = t.result x (siteValue ρ) k := by
  induction t generalizing k with
  | value a => cases a <;> rfl
  | call a =>
    change ((ρ (.site k)).1,(joined (.var binder) (site (n := n) k).row).eval Common.model (decode s (root ρ x))) =
      evalRows x.2 (ρ (.site k))
    rw [ground_row_join]
    rfl
  | pair l r il ir =>
    have product (a b : Code n) : valCode s (root ρ x) (data .pair a b) =
        productComp (valCode s (root ρ x) a) (valCode s (root ρ x) b) := by
      exact Prod.ext rfl (ground_row_join _ _ _ _)
    rw [Tree.code,product,il,ir]
    rfl

theorem source_uses_append (s : Nat) (ρ : Port n → Computation) (l r : List (Call n))
    (ks fs : List Form) (shape : l.length = ks.length) :
    sourceUses s ρ (l++r) (ks++fs) = List.append (sourceUses s ρ l ks) (sourceUses s ρ r fs) := by
  induction l generalizing ks with
  | nil =>
    have e : ks = [] := List.length_eq_zero_iff.mp shape.symm
    subst ks
    rfl
  | cons q qs ih =>
    cases ks with
    | nil => cases shape
    | cons k tail =>
      have shorter : qs.length = tail.length := Nat.succ.inj shape
      cases k with
      | bare => exact congrArg (List.cons _) (ih _ shorter)
      | independent => exact congrArg (List.cons _) (ih _ shorter)

theorem call_count_matches_forms (t : Tree) (k : Nat) :
    (t.calls k : List (Call n)).length = t.forms.length := by
  induction t generalizing k with
  | value a | call a => rfl
  | pair l r il ir => simp only [Tree.calls,Tree.forms,List.length_append,il,ir]

theorem compiled_uses_match (t : Tree) (s : Nat) (ρ : Port n → Computation) (k : Nat) :
    sourceUses s ρ (t.calls k) t.forms = t.uses (siteValue ρ) k := by
  induction t generalizing k with
  | value a => rfl
  | call a => cases a <;> rfl
  | pair l r il ir =>
    simp only [Tree.calls,Tree.forms,source_uses_append _ _ _ _ _ _ (call_count_matches_forms l k),il,ir,Tree.uses]
    rfl

theorem retained_sealed_tree_model (t : Tree) (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ (sealedRoot (t.calls 0) (t.code 0)) =
      let x := closeRoot (ρ .argument) (t.uses (siteValue ρ) 0)
      fnValue x (t.result x (siteValue ρ) 0) rowEmpty := by
  rw [sealed_root_matches s ρ _ t.forms _ (forms_are_generated_from_code t 0),
    compiled_uses_match]
  let x := closeRoot (ρ .argument) (t.uses (siteValue ρ) 0)
  exact congrArg (fun y => fnValue x y rowEmpty) (code_tree_matches t s ρ x 0)

end Yulang.I146.C701.TreeModel
