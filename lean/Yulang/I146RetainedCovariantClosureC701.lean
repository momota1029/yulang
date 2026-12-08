import Yulang.I146RootSelfDemandC700

/-! The exact same finite clipping principle works for every
covariantly root-dependent argument, not just a direct name. It
does not assert that a contravariant argument is safe. No source
or runtime entry is frozen by this algebra. -/
namespace Yulang.I146.C701.Covariant

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared.Assembly (CallArrows)
open Yulang.I146.C699.Local.Seed.Transport (CapturedInput clamp clamp_le_raw
  raw_le_clamp_of_calls clamp_fits_local narrow_captured_call)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

structure ArgModel where
  eval : Computation → Computation
  mono : ∀ {x y}, Comp.le Common.model x y → Comp.le Common.model (eval x) (eval y)

def ArgModel.embed (x : CapturedInput) : ArgModel := ⟨x.eval,x.narrow⟩

def ArgModel.pair (a b : ArgModel) : ArgModel :=
  ⟨fun x => productComp (a.eval x) (b.eval x),by
    intro x y h
    have A := a.mono h
    have B := b.mono h
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨A.1,B.1⟩,
      fun k m => m.elim (fun hit => .inl (A.2 k hit)) (fun hit => .inr (B.2 k hit))⟩⟩

theorem pair_is_covariant (a b : ArgModel) (x y : Computation) (h : Comp.le Common.model x y) :
    Comp.le Common.model (productComp (a.eval x) (b.eval x))
      (productComp (a.eval y) (b.eval y)) := (a.pair b).mono h

abbrev Demands := List (ArgModel × Computation)

def written (ds : Demands) (x : Computation) : List (Computation × Computation) :=
  ds.map fun d => (d.1.eval x,d.2)

def satisfies (ds : Demands) (x : Computation) : Prop :=
  ∀ d ∈ ds, Common.Subtype x.1 (Comp.arrow Common.model (d.1.eval x) d.2)

def clipped (ds : Demands) (x : Computation) : Computation := clamp x (written ds x)

theorem clipped_is_lower (ds : Demands) (x : Computation) :
    Comp.le Common.model (clipped ds x) x := clamp_le_raw _ _

theorem admitted_clipping_is_equivalent (ds : Demands) (x : Computation) (good : satisfies ds x) :
    Comp.le Common.model x (clipped ds x) := by
  apply raw_le_clamp_of_calls
  intro arrow member
  obtain ⟨pair,h,eq⟩ := List.mem_map.mp member
  obtain ⟨d,seen,rfl⟩ := List.mem_map.mp h
  exact eq ▸ good d seen

theorem clipped_matches_own_demands (ds : Demands) (x : Computation) : satisfies ds (clipped ds x) := by
  intro d seen
  have lower := d.1.mono (clipped_is_lower ds x)
  have writtenEarlier :
      Comp.arrow Common.model (d.1.eval x) d.2 ∈ CallArrows (written ds x) :=
    List.mem_map.mpr ⟨(d.1.eval x,d.2),List.mem_map.mpr ⟨d,seen,rfl⟩,rfl⟩
  exact narrow_captured_call lower (clamp_fits_local _ _ _ writtenEarlier)

theorem all_covariant_demand_models (ds : Demands) (body : Computation → Computation)
    (stable : ∀ {x y}, Comp.le Common.model x y → Comp.le Common.model y x →
      Comp.le Common.model (body x) (body y)) (out : Computation) :
    (∃ x, satisfies ds x ∧ Comp.le Common.model (fnValue x (body x) rowEmpty) out) ↔
      (∃ raw, Comp.le Common.model (fnValue (clipped ds raw) (body (clipped ds raw)) rowEmpty) out) := by
  constructor
  · rintro ⟨x,good,le⟩
    have down := clipped_is_lower ds x
    have up := admitted_clipping_is_equivalent ds x good
    exact ⟨x,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨up,stable down up,Common.rowLe_refl _⟩) le⟩
  · rintro ⟨x,above⟩
    exact ⟨clipped ds x,clipped_matches_own_demands ds x,above⟩

end Yulang.I146.C701.Covariant
