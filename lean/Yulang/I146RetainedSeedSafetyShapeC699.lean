import Yulang.I146RetainedSeedReadbackC699

/-! Observable distinction between the new seed route and the old
route. A successful route outside the old guard cannot silently
reinterpret a constrained formal as an unconstrained one. -/
namespace Yulang.I146.C699.Local.Seed

open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (owned withheld noDemandMentions Demand)
open Yulang.I146.C699.Local.Higher (ClosePolicy State closeFormal prior_head_saved)
open Yulang.I145.C697.Surface (Existing check_exact)

theorem seed_gate_preserves_ledger (policy : ClosePolicy n)
    (slot ticket : Nat) (body code : Code n) (a b : State n) (tail : List Nat)
    (stack : a.active = slot :: tail)
    (outward : noDemandMentions slot (a.internal.calls ++
      (withheld slot a.localDemands).map Demand.call) = false)
    (got : closeSeed policy slot ticket body a = some (code,b)) :
    owned slot a.localDemands = [] ∧ Existing body.ty ∧
      code = unclippedArrow slot body ∧ b.active = tail ∧
      b.internal = a.internal ∧ b.localDemands = a.localDemands := by
  simp [closeSeed,stack,outward] at got
  obtain ⟨⟨empty,typeOK⟩,rfl,rfl⟩ := got
  have noOwner (c : Demand n) (m : c ∈ a.localDemands) : c.owner ≠ .formal slot := by
    intro isSlot
    have owns := (Yulang.I146.C699.Local.owned_iff slot a.localDemands c.call).mpr ⟨c,m,isSlot,rfl⟩
    rw [empty] at owns
    cases owns
  exact ⟨empty,(check_exact _).mp typeOK,rfl,rfl,rfl,prior_head_saved noOwner⟩

theorem seed_plain_route_still_uses_old_check (policy : ClosePolicy n)
    (slot ticket : Nat) (body : Code n) (a : State n) (t : List Nat)
    (stack : a.active = slot :: t)
    (guard : noDemandMentions slot (a.internal.calls ++
      (withheld slot a.localDemands).map Demand.call) = true) :
    closeSeed policy slot ticket body a = closeFormal policy slot ticket body a := by
  simp [closeSeed,stack,guard]

end Yulang.I146.C699.Local.Seed
