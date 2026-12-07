import Yulang.I143SymbolicSend688

/-! A symbolic occurrence contains the same source center as its value
positions. Ground filtering compares invariant type arguments under one
valuation and preserves the existing zero-weight protection convention.
This is an exact interface bridge, not an implementation of allocation. -/
namespace Yulang.I143.C688.SymbolicFamilyRows
open SymbolicCenter (Ref GroundMatch)
open Common (Ty Equivalent)

structure Occ (n : Nat) where
  target : Ref n
  weight : List Int

structure Ground where
  declaration : Nat
  parameter : Ty
  weight : List Int

abbrev SourceRow (n : Nat) := Occ n → Prop
abbrev GroundRow := Ground → Prop

def instantiate (e : Fin n → Ty) (x : Occ n) : Ground :=
  ⟨x.target.declaration,e x.target.center,x.weight⟩

def Rel (x y : Ground) : Prop :=
  x.declaration = y.declaration ∧ Equivalent x.parameter y.parameter ∧ x.weight = y.weight

def zero (w : List Int) : Prop := ∀ i ∈ w, i = 0

def GroundHandled (active x : Ground) : Prop :=
  active.declaration = x.declaration ∧ Equivalent active.parameter x.parameter ∧ zero x.weight

def handled (e : Fin n → Ty) (active : Ref n) (x : Occ n) : Prop :=
  GroundMatch e active x.target ∧ zero x.weight

def sourceRem (e : Fin n → Ty) (active : Ref n) (row : SourceRow n) : SourceRow n :=
  fun x => row x ∧ ¬ handled e active x

def namedRem (active : Ref n) (row : SourceRow n) : SourceRow n :=
  fun x => row x ∧ ¬ (active = x.target ∧ zero x.weight)

def image (e : Fin n → Ty) (row : SourceRow n) : GroundRow :=
  fun y => ∃ x, row x ∧ Rel (instantiate e x) y

def groundRem (active : Ground) (row : GroundRow) : GroundRow :=
  fun y => row y ∧ ¬ GroundHandled active y

theorem handled_congr {x y : Ground} (active : Ground) (h : Rel x y) :
    GroundHandled active x ↔ GroundHandled active y := by
  obtain ⟨decl,⟨forward,reverse⟩,weights⟩ := h
  unfold GroundHandled
  constructor
  · rintro ⟨d,⟨a,b⟩,write⟩
    exact ⟨d.trans decl,⟨Common.subtype_trans a forward,Common.subtype_trans reverse b⟩,weights ▸ write⟩
  · rintro ⟨d,⟨a,b⟩,write⟩
    exact ⟨d.trans decl.symm,⟨Common.subtype_trans a reverse,Common.subtype_trans forward b⟩,weights.symm ▸ write⟩

theorem handled_inst (e : Fin n → Ty) (active : Ref n) (x : Occ n) :
    GroundHandled (instantiate e ⟨active,[]⟩) (instantiate e x) ↔ handled e active x := by
  unfold GroundHandled instantiate handled GroundMatch
  exact ⟨fun ⟨d,m,w⟩ => ⟨⟨d,m⟩,w⟩,fun ⟨⟨d,m⟩,w⟩ => ⟨d,m,w⟩⟩

theorem residual_exact (e : Fin n → Ty) (active : Ref n) (row : SourceRow n) (y : Ground) :
    image e (sourceRem e active row) y ↔ groundRem (instantiate e ⟨active,[]⟩) (image e row) y := by
  constructor
  · rintro ⟨x,⟨mem,notCaptured⟩,same⟩
    exact ⟨⟨x,mem,same⟩,fun gone =>
      notCaptured ((handled_inst e active x).mp ((handled_congr _ same).mpr gone))⟩
  · rintro ⟨⟨x,mem,same⟩,denied⟩
    exact ⟨x,⟨mem,fun captured =>
      denied ((handled_congr _ same).mp ((handled_inst e active x).mpr captured))⟩,same⟩

theorem named_valid_on_separated (e : Fin n → Ty) (active : Ref n) (row : SourceRow n)
    (separates : ∀ x, row x → zero x.weight → GroundMatch e active x.target → active = x.target) (y : Ground) :
    image e (namedRem active row) y ↔ groundRem (instantiate e ⟨active,[]⟩) (image e row) y := by
  rw [← residual_exact e active row y]
  unfold image
  apply exists_congr
  intro x
  apply and_congr
  · unfold namedRem sourceRem handled
    constructor
    · rintro ⟨p,no⟩
      exact ⟨p,fun ⟨same,w⟩ => no ⟨separates x p w same,w⟩⟩
    · rintro ⟨p,no⟩
      exact ⟨p,fun ⟨same,w⟩ => no ⟨same ▸ SymbolicCenter.reflexive e _,w⟩⟩
  · rfl

theorem protected_survives (e : Fin n → Ty) (active : Ref n) (row : SourceRow n) (x : Occ n)
    (present : row x) (isProtected : ¬ zero x.weight) :
    groundRem (instantiate e ⟨active,[]⟩) (image e row) (instantiate e x) := by
  apply (residual_exact _ _ _ _).mp
  exact ⟨x,⟨present,fun h => isProtected h.2⟩,⟨rfl,⟨Common.subtype_refl _,Common.subtype_refl _⟩,rfl⟩⟩

def codesFaithfully (e : Fin n → Ty) (key : Ref n → Nat) : Prop :=
  ∀ a b, key a = key b ↔ GroundMatch e a b

theorem numeric_only_after_instantiation (e : Fin n → Ty) (key : Ref n → Nat)
    (faithful : codesFaithfully e key) (active : Ref n) (x : Occ n) :
    CommonSignedRows.Capturable [key active] (key x.target,x.weight) ↔ handled e active x := by
  change (key x.target ∈ [key active] ∧ zero x.weight) ↔ _
  simp only [List.mem_singleton,handled]
  exact and_congr ⟨fun h => (faithful active x.target).mp h.symm,fun h => ((faithful active x.target).mpr h).symm⟩ Iff.rfl

end Yulang.I143.C688.SymbolicFamilyRows
