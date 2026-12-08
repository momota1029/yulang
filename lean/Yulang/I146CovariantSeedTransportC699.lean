import Yulang.I146RetainedSeedSafetyShapeC699

/-! Requiring a captured callee to accept the raw seed is sufficient
to call it with the narrowed seed, but only when that argument moves
covariantly. A bare direct variable has exactly this property. -/
namespace Yulang.I146.C699.Local.Seed.Transport

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared.Assembly (CallArrows conjunction conjunction_is_lower_for_all)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Common (rowEmpty)

def clamp (x : Computation) (localUses : List (Computation × Computation)) : Computation :=
  (.inter x.1 (conjunction (CallArrows localUses)),x.2)

theorem clamp_le_raw (x : Computation) (localUses : List (Computation × Computation)) :
    Comp.le Common.model (clamp x localUses) x := by
  exact ⟨upper_left _ _,Common.rowLe_refl _⟩

theorem clamp_satisfies_calls (x : Computation) (localUses : List (Computation × Computation))
    (a b : Computation) (present : (a,b) ∈ localUses) :
    Common.Subtype (clamp x localUses).1 (Comp.arrow Common.model a b) := by
  have lower : Common.Subtype (clamp x localUses).1 (conjunction (CallArrows localUses)) :=
    upper_right _ _
  exact (conjunction_is_lower_for_all _ _).mp lower _ (List.mem_map.mpr ⟨(a,b),present,rfl⟩)

theorem raw_le_clamp_of_calls (x : Computation) (localUses : List (Computation × Computation))
    (ready : ∀ ty ∈ CallArrows localUses, Common.Subtype x.1 ty) :
    Comp.le Common.model x (clamp x localUses) :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,(conjunction_is_lower_for_all _ _).mpr ready⟩,
    Common.rowLe_refl _⟩

theorem narrow_captured_call {r x p : Computation} {f : Common.Ty}
    (narrow : Comp.le Common.model r x)
    (given : Common.Subtype f (Comp.arrow Common.model x p)) :
    Common.Subtype f (Comp.arrow Common.model r p) := by
  have arrow := (arrow_le x p r p rowEmpty rowEmpty).mpr ⟨narrow,comp_refl _,Common.rowLe_refl _⟩
  exact Common.subtype_trans given arrow.1

theorem direct_outward_call_only_needs_raw (f : Common.Ty)
    (x p : Computation) (localUses : List (Computation × Computation))
    (captured : Common.Subtype f (Comp.arrow Common.model x p)) :
    Common.Subtype f (Comp.arrow Common.model (clamp x localUses) p) :=
  narrow_captured_call (clamp_le_raw x localUses) captured

inductive CapturedInput where
  | direct
  | fixed (input : Computation)

def CapturedInput.eval (input : CapturedInput) (x : Computation) : Computation :=
  match input with
  | .direct => x
  | .fixed c => c

theorem CapturedInput.narrow (i : CapturedInput) {x y : Computation}
    (q : Comp.le Common.model x y) : Comp.le Common.model (i.eval x) (i.eval y) := by
  cases i with
  | direct => exact q
  | fixed c => exact comp_refl c

def FitsLocal (x : Computation) (calls : List (Computation × Computation)) : Prop :=
  ∀ t ∈ CallArrows calls, Common.Subtype x.1 t

def FitsCapture (f : Common.Ty) (x : Computation)
    (calls : List (CapturedInput × Computation)) : Prop :=
  ∀ c ∈ calls, Common.Subtype f (Comp.arrow Common.model (c.1.eval x) c.2)

theorem capture_narrow_mono {f : Common.Ty} {x y : Computation}
    {calls : List (CapturedInput × Computation)}
    (q : Comp.le Common.model x y) (fit : FitsCapture f y calls) :
    FitsCapture f x calls := fun c m => narrow_captured_call (c.1.narrow q) (fit c m)

theorem clamp_fits_local (x : Computation) (calls : List (Computation × Computation)) :
    FitsLocal (clamp x calls) calls :=
  (conjunction_is_lower_for_all _ _).mp (upper_right _ _)

theorem direct_outward_joint_models (callee : Common.Ty) (inner : List (Computation × Computation))
    (outer : List (CapturedInput × Computation)) (body : Computation → Prop)
    (stable : ∀ x y, Comp.le Common.model x y → Comp.le Common.model y x → body x → body y) :
    (∃ x, FitsLocal x inner ∧ FitsCapture callee x outer ∧ body x) ↔
      ∃ raw, FitsCapture callee raw outer ∧ body (clamp raw inner) := by
  constructor
  · rintro ⟨x,di,do_,b⟩
    exact ⟨x,do_,stable _ _ (raw_le_clamp_of_calls x inner di) (clamp_le_raw x inner) b⟩
  · rintro ⟨x,outerOK,read⟩
    exact ⟨clamp x inner,clamp_fits_local x inner,
      capture_narrow_mono (clamp_le_raw x inner) outerOK,read⟩

end Yulang.I146.C699.Local.Seed.Transport
