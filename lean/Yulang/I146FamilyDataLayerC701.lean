import Yulang.I146FamilyDataReadbackC701
import Yulang.I146RetainedTreeLayerC701

namespace Yulang.I146.C701.FamilyData

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Scheme Valuation Typed Outcome)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I146.C701.TreeModel (dataAndSelf)
open Yulang.I143.C679.LetEta (comp_refl)

theorem parsed_family_ast {table : List (SymbolicCenter.Ref n)}
    (ast : Resolved 1) (e : Expr table) (made : parse table ast = some e) : e.ast = ast := by
  induction ast generalizing e with
  | lit b => exact congrArg Expr.ast (Option.some.inj made.symm)
  | emptyRecord => exact congrArg Expr.ast (Option.some.inj made.symm)
  | request op p ih =>
    cases p with
    | lit b =>
      cases b <;> simp only [parse] at made
      all_goals try cases made
      split at made
      · obtain rfl := Option.some.inj made.symm
        rfl
      · cases made
    | _ => cases made
  | pair a b ia ib =>
    simp only [parse,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨x,l,y,r,rfl⟩ := made
    rw [Expr.ast,ia _ l,ib _ r]
  | variant k a ia =>
    simp only [parse,Option.map_eq_some_iff] at made
    obtain ⟨child,h,rfl⟩ := made
    rw [Expr.ast,ia _ h]
  | _ => cases made

theorem actual_family_membership_exact (i : SymbolicEntry.Input n)
    (found : (parse i.table i.ast).isSome = true) : FamilyExact i := by
  obtain ⟨t,yes⟩ := Option.isSome_iff_exists.mp found
  have AST := parsed_family_ast i.ast t yes
  have recognized := family_data_is_an_actual_checked_scheme t
  exact (show t.input = i from by cases i; simp_all [Expr.input]) ▸ recognized

def familyDataTest : Program s n → Bool
  | .family i => (parse i.table i.ast).isSome
  | .ground _ => false

def indexedScheme (i : SymbolicEntry.Input n) (r : Readback (Port n))
    (models : ∀ v out, Typed (Program.family (s := s) i) v out ↔
      ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) : Scheme (Program.family (s := s) i) where
  form := .packed
  Params := Port n → Computation
  instantiate := fun v free => modelOf r 1 (putCenters v free)
  sound := fun v free => (models v _).mpr ⟨putCenters v free,centers_restored _ _,comp_refl _⟩

theorem indexed_scheme_exact (i : SymbolicEntry.Input n) (r : Readback (Port n))
    (models : ∀ v out, Typed (Program.family (s := s) i) v out ↔
      ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (indexedScheme i r models).Up v out := by
  refine (models v out).trans ?_
  constructor
  · rintro ⟨ρ,ok,exactly⟩
    refine ⟨ρ,?_⟩
    change r.Up 1 (putCenters v ρ) out
    rwa [restores_only_centers v ρ ok]
  · rintro ⟨ρ,up⟩
    exact ⟨putCenters v ρ,centers_restored _ _,up⟩

private def layerScheme : ∀ {s n} (i : Program s n), familyDataTest i = true → Scheme i
  | _,_,.ground _,off => False.elim (by cases off)
  | _,_,.family i,inside =>
    match seen : dataFirst (.family (s := 1) i) with
    | some r => indexedScheme i r (by
        obtain ⟨other,got,models⟩ := actual_family_membership_exact i inside
        have same := Option.some.inj (got.symm.trans seen)
        subst other
        exact models)
    | none => False.elim (by
        obtain ⟨_,got,_⟩ := actual_family_membership_exact i inside
        rw [seen] at got
        cases got)

theorem family_layer_exact (i : Program s n) (h : familyDataTest i = true)
    (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (layerScheme i h).Up v out := by
  cases i with
  | ground i => cases h
  | family i =>
    obtain ⟨r,got,proof⟩ := actual_family_membership_exact i h
    simp only [layerScheme]
    split
    · rename_i q seen
      have eq := Option.some.inj (seen.symm.trans got)
      subst q
      exact indexed_scheme_exact i r proof v out
    · rename_i missing
      rw [missing] at got
      cases got

def familyLayer : Layer := ⟨familyDataTest,layerScheme,family_layer_exact⟩
def certifiedSlices : Layer := combine dataAndSelf familyLayer

theorem closed_family_uses_actual_residual (i : SymbolicEntry.Input n)
    (h : (parse i.table i.ast).isSome = true) :
    let j : Program s n := .family i
    ∃ a : Scheme j, advance certifiedSlices j (prepare j) = .returned [a] ∧
      ∀ v out, (original j).Holds v out ↔ a.Up v out := by
  dsimp only
  let j : Program s n := .family i
  have membership : certifiedSlices.test j = true := by
    change (dataAndSelf.test j || familyDataTest j) = true
    have yes : familyDataTest j = true := h
    simp only [yes,Bool.or_true]
  have got := task_support_makes_single_checked_result certifiedSlices j (prepare j) (original j) rfl membership
  exact ⟨certifiedSlices.scheme j membership,got.1,got.2⟩

end Yulang.I146.C701.FamilyData
