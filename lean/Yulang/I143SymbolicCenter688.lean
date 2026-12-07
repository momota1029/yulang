import Yulang.I143FamilyLocalBarrier688

/-! A source center is the name of a valuation slot, not a complete
invariant key. A ground comparison consults that valuation; a proof of
uniform equality over all valuations recovers the original source identity.
No numeric allocation for distinct family instances is imposed. -/
namespace Yulang.I143.C688.SymbolicCenter
open Yulang.I143.C687
open Common (Ty Subtype Equivalent)
open Core.PresenceGeneration (Comp)

structure Ref (n : Nat) where
  declaration : Nat
  center : Fin n
  deriving DecidableEq

def GroundMatch (e : Fin n → Ty) (x y : Ref n) : Prop :=
  x.declaration = y.declaration ∧ Equivalent (e x.center) (e y.center)

theorem reflexive (e : Fin n → Ty) (x : Ref n) : GroundMatch e x x :=
  ⟨rfl,Common.subtype_refl _,Common.subtype_refl _⟩

theorem symmetric (e : Fin n → Ty) (x y : Ref n) (h : GroundMatch e x y) : GroundMatch e y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem transitive (e : Fin n → Ty) (x y z : Ref n) (h : GroundMatch e x y) (k : GroundMatch e y z) :
    GroundMatch e x z :=
  ⟨h.1.trans k.1,Common.subtype_trans h.2.1 k.2.1,Common.subtype_trans k.2.2 h.2.2⟩

theorem int_not_bottom : ¬ Subtype (.base .int) .bottom := by
  intro h
  have bad := (MixedFamilyLimits.bottom_test (.base .int)).mp h
  contradiction

theorem same_name_exact (x y : Ref n) : (∀ e, GroundMatch e x y) ↔ x = y := by
  constructor
  · intro all
    have decl := (all (fun _ => .bottom)).1
    have ctr : x.center = y.center := by
      apply Classical.byContradiction
      intro ne
      let v : Fin n → Ty := fun k => if k = x.center then .base .int else .bottom
      have bound := (all v).2.1
      have xx : v x.center = .base .int := by simp [v]
      have yy : v y.center = .bottom := by simp [v,Ne.symm ne]
      rw [xx,yy] at bound
      exact int_not_bottom bound
    cases x; cases y
    congr
  · rintro rfl e
    exact reflexive e x

theorem distinct_can_alias (x y : Ref n) (sameDecl : x.declaration = y.declaration) :
    GroundMatch (fun _ => .base .bool) x y :=
  ⟨sameDecl,Common.subtype_refl _,Common.subtype_refl _⟩

theorem same_decl_different_center_varies (x y : Ref n) (sameDecl : x.declaration = y.declaration)
    (separate : x.center ≠ y.center) :
    (∃ e, GroundMatch e x y) ∧ (∃ e, ¬ GroundMatch e x y) := by
  refine ⟨⟨_,distinct_can_alias x y sameDecl⟩,?_⟩
  let v : Fin n → Ty := fun k => if k = x.center then .base .int else .bottom
  refine ⟨v,fun h => ?_⟩
  have b := h.2.1
  have xx : v x.center = .base .int := by simp [v]
  have yy : v y.center = .bottom := by simp [v,Ne.symm separate]
  rw [xx,yy] at b
  exact int_not_bottom b

def rename (r : Fin n → Fin m) (x : Ref n) : Ref m :=
  ⟨x.declaration,r x.center⟩

theorem rename_matches (r : Fin n → Fin m) (x y : Ref n) (e : Fin m → Ty) :
    GroundMatch e (rename r x) (rename r y) ↔ GroundMatch (e ∘ r) x y := Iff.rfl

def extend (e : Fin n → Ty) (later : Fin m → Ty) : Fin (n + m) → Ty :=
  Fin.addCases e later

theorem capture_kept (e : Fin n → Ty) (later : Fin m → Ty) (x : Ref n) :
    extend e later (rename (Fin.castAdd m) x).center = e x.center := by
  simp [rename,extend]

theorem capture_comparison (e : Fin n → Ty) (later : Fin m → Ty) (x y : Ref n) :
    GroundMatch (extend e later) (rename (Fin.castAdd m) x) (rename (Fin.castAdd m) y) ↔ GroundMatch e x y := by
  unfold GroundMatch
  rw [capture_kept,capture_kept]
  rfl

end Yulang.I143.C688.SymbolicCenter
