import Yulang.I146RemainingCoreBoundaryC699

/-! Next-step lemma only: positive product arguments admit the same
narrowing as a bare formal. No new production route is enabled, and
other compound constructors are not treated as covariant by default. -/
namespace Yulang.I146.C699.Local.ClosedHigher.PairProbe

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (plug plug_at plug_name_else plug_else localKey Fits callPair)
open Yulang.I145.C696.Readback (typeSlots)
open Yulang.I145.C697.Clamp (row_agrees)

def pairPositive (key : Name (Port n)) : TyTerm (Name (Port n)) → Bool
  | .var _ => true
  | .pair a b => pairPositive key a && pairPositive key b
  | t => !(typeSlots t).contains key

theorem paired_input_covariant (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (t : TyTerm (Name (Port n))) (ok : pairPositive (localKey j) t = true)
    {x y : Computation} (le : Comp.le Common.model x y) :
    Common.Subtype (t.eval Common.model (decode s (plug ρ j x)))
      (t.eval Common.model (decode s (plug ρ j y))) := by
  have independent (body : TyTerm (Name (Port n))) (ignore : localKey j ∉ typeSlots body) :
      Common.Subtype (body.eval Common.model (decode s (plug ρ j x)))
        (body.eval Common.model (decode s (plug ρ j y))) := by
    have eq := Yulang.I145.C696.Readback.type_eval_agrees body (decode s (plug ρ j x)) (decode s (plug ρ j y))
      (fun k mem => by
        have non : k ≠ localKey j := fun same => ignore (same ▸ mem)
        rw [plug_name_else _ _ _ _ _ non,plug_name_else _ _ _ _ _ non])
    rw [eq]
    exact Common.subtype_refl _
  induction t with
  | var k =>
    by_cases h : k = localKey j
    · subst k
      change Common.Subtype (plug ρ j x (.site j)).1 (plug ρ j y (.site j)).1
      rw [plug_at,plug_at]
      exact le.1
    · change Common.Subtype (decode s (plug ρ j x) k).1 (decode s (plug ρ j y) k).1
      rw [plug_name_else _ _ _ _ _ h,plug_name_else _ _ _ _ _ h]
      exact Common.subtype_refl _
  | pair a b ha hb =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact (Common.common_pair_iff _ _ _ _).mpr ⟨ha left,hb right⟩
  | _ => apply independent; simpa [pairPositive] using ok

theorem paired_computation_covariant (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (c : Code n) (safe : pairPositive (localKey j) c.ty = true)
    {x y : Computation} (le : Comp.le Common.model x y) (same : x.2 = y.2) :
    Comp.le Common.model (c.eval Common.model (decode s (plug ρ j x)))
      (c.eval Common.model (decode s (plug ρ j y))) := by
  refine ⟨paired_input_covariant s ρ j c.ty safe le,?_⟩
  have rows (k : Name (Port n)) : (decode s (plug ρ j x) k).2 = (decode s (plug ρ j y) k).2 := by
    by_cases eq : k = localKey j
    · subst k
      change (plug ρ j x (.site j)).2 = (plug ρ j y (.site j)).2
      rw [plug_at,plug_at,same]
    · rw [plug_name_else _ _ _ _ _ eq,plug_name_else _ _ _ _ _ eq]
  change Common.rowLe (c.row.eval Common.model (decode s (plug ρ j x)))
    (c.row.eval Common.model (decode s (plug ρ j y)))
  rw [row_agrees _ _ rows c.row]
  exact Common.rowLe_refl _

def pairGuard (slot : Nat) (q : Call n) : Bool :=
  q.site != slot && pairPositive (localKey slot) q.input.ty

theorem paired_outward_ledger_weakens (s : Nat) (ρ : Port n → Computation) (slot : Nat)
    (outer : List (Call n)) (guards : outer.all (pairGuard slot) = true)
    {raw narrow f : Computation} (lower : Comp.le Common.model narrow raw) (sameRow : narrow.2 = raw.2)
    (fit : Fits s (plug ρ slot raw) f outer) :
    Fits s (plug ρ slot narrow) f outer := by
  intro c mem
  obtain ⟨notSlot,shape⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp guards) c mem)
  have elsewhere : c.site ≠ slot := by simpa using notSlot
  have same (x : Computation) :
      (callPair s (plug ρ slot x) c).2 = ρ (.site c.site) :=
    plug_else _ _ _ _ (fun eq => elsewhere (Port.site.inj eq))
  have prior := fit c mem
  rw [same raw] at prior
  rw [same narrow]
  exact Yulang.I146.C699.Local.Seed.Transport.narrow_captured_call
    (paired_computation_covariant s ρ slot c.input shape lower sameRow) prior

theorem actual_pair_pattern_is_positive (slot : Nat) :
    pairPositive (localKey (n := n) slot) (.pair (.var (localKey slot)) (.base .unit)) = true := rfl

end Yulang.I146.C699.Local.ClosedHigher.PairProbe
