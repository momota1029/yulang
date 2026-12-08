import Yulang.I146RetainedTreeReadbackC701

/-! The actual readback is total for the closed recursive source slice.
The parameterization of the checked scheme covers all value-and-row
assignments, not only a chosen solution or a selected example. -/
namespace Yulang.I146.C701.TreeModel

open Core.PresenceGeneration (Comp CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Higher (demand)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C699.Local (finMeet)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.SelfDemand (sealedRoot rootCode substituteRoot)
open Yulang.I146.C701.Walk (retainedDisplay)
open Yulang.I145.C696.Readback (typeSlots rowSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.ReadbackTotal
open Common (rowEmpty)

theorem arg_surface (a : Arg) : Existing (a.code (n := n)).ty ∧ CodeClear (a.code (n := n)) := by
  cases a with
  | root => exact ⟨.var _,clear_code_variable (fun _ h => by cases h)⟩
  | lit b => exact ⟨.base _,clear_pure clear_nil⟩

theorem site_surface (j : Nat) : Existing (site (n := n) j).ty ∧ CodeClear (site (n := n) j) :=
  ⟨.var _,clear_code_variable (fun _ h => by cases h)⟩

theorem tree_surface (t : Tree) (k : Nat) :
    Existing (t.code (n := n) k).ty ∧ CodeClear (t.code (n := n) k) := by
  induction t generalizing k with
  | value a => exact arg_surface a
  | call a =>
    have A := arg_surface (n := n) .root
    have B := site_surface (n := n) k
    exact ⟨B.1,⟨B.2.1,clear_joined A.2.2 B.2.2⟩⟩
  | pair l r il ir =>
    have L := il k
    have R := ir (k+l.count)
    exact ⟨.pair L.1 R.1,⟨clear_append L.2.1 R.2.1,clear_joined L.2.2 R.2.2⟩⟩

theorem calls_surface (t : Tree) (k : Nat) (c : Call n) (h : c ∈ t.calls k) :
    Existing c.input.ty ∧ CodeClear c.input := by
  induction t generalizing k with
  | value a => cases h
  | call a =>
    obtain rfl := List.mem_singleton.mp h
    exact arg_surface a
  | pair l r il ir =>
    exact (List.mem_append.mp h).elim (il k) (ir (k+l.count))

theorem meet_surface (ls : List (Call n))
    (good : ∀ c ∈ ls, Existing c.input.ty ∧ CodeClear c.input) :
    Existing (finMeet ls) ∧ NamesClear (typeSlots (finMeet ls)) := by
  induction ls with
  | nil => exact ⟨.top,clear_nil⟩
  | cons q qs ih =>
    have A := good q List.mem_cons_self
    have B := site_surface (n := n) q.site
    have R := ih (fun x h => good x (List.mem_cons.mpr (.inr h)))
    exact ⟨.inter (.arrow _ _ A.1 B.1) R.1,
      clear_append (clear_append (clear_append (clear_append A.2.1 A.2.2) B.2.1) B.2.2) R.2⟩

theorem seal_surface_of (ls : List (Call n)) (body : Code n)
    (H : Existing body.ty ∧ CodeClear body)
    (good : ∀ c ∈ ls, Existing c.input.ty ∧ CodeClear c.input) :
    Existing (sealedRoot ls body).ty ∧ CodeClear (sealedRoot ls body) := by
  have M := meet_surface ls good
  have P := arg_surface (n := n) .root
  have R : Existing (rootCode ls).ty ∧ CodeClear (rootCode ls) :=
    ⟨.inter P.1 M.1,⟨clear_append P.2.1 M.2,P.2.2⟩⟩
  have asTy (x : Name (Port n)) : Existing (substituteRoot ls x).ty := by
    unfold substituteRoot
    split
    · exact R.1
    · exact .var x
  have asClear (x : Name (Port n)) (keep : ∀ d, .visible d ≠ x) :
      CodeClear (substituteRoot ls x) := by
    unfold substituteRoot
    split
    · exact R.2
    · exact clear_code_variable keep
  have E := existing_subst H.1 _ asTy
  have N := code_clear_subst body _ H.2 asClear
  exact ⟨.arrow _ _ R.1 E,clear_pure (clear_append (clear_append (clear_append
    R.2.1 R.2.2) N.1) N.2)⟩

theorem tree_checked (t : Tree) :
    ∃ r, checked [] (sealedRoot (t.calls 0 : List (Call n)) (t.code 0)) = some r := by
  let c := sealedRoot (t.calls 0 : List (Call n)) (t.code 0)
  have H := seal_surface_of (n := n) (t.calls 0) (t.code 0) (tree_surface t 0) (fun _ h => calls_surface t 0 _ h)
  exact checked_total_given_surface [] c H.1 (fun k mem => False.elim (clear_code_names c H.2 k mem))

def combineValuation (raw : Computation) (ρ : Results) : Port n → Computation
  | .argument => raw
  | .site j => ρ j
  | _ => (.bottom,rowEmpty)

theorem actual_tree_readback_exact (t : Tree) (self : t.hasSelf = true) :
    ∃ r : Readback (Port n), retainedDisplay (t.input (s := s)) = some r ∧
      ∀ out, Declarative (t.input (s := s)) out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,check⟩ := tree_checked (n := n) t
  have compared := (checked_contract _ _ _ check).2.2
  have got : retainedDisplay (t.input (s := s)) = some r := by
    simpa only [retainedDisplay,runtime_compiles_sealed_tree t self,bind,Option.bind_some] using check
  refine ⟨r,got,fun out => (closed_tree_models t 0 out).trans ?_⟩
  constructor
  · rintro ⟨ρ,raw,bound⟩
    refine ⟨combineValuation raw ρ,(compared s _ _).mpr ?_⟩
    change Comp.le Common.model (valCode s (combineValuation raw ρ)
      (sealedRoot (t.calls 0) (t.code 0))) out
    rw [retained_sealed_tree_model]
    exact bound
  · rintro ⟨ρ,up⟩
    have obtained : Comp.le Common.model (valCode s ρ (sealedRoot (t.calls 0) (t.code 0))) out :=
      (compared s ρ out).mp up
    rw [retained_sealed_tree_model] at obtained
    exact ⟨siteValue ρ,ρ .argument,obtained⟩

end Yulang.I146.C701.TreeModel
