import Yulang.I146CovariantSeedGenericC699

/-! The stack restoration obligation is the same for all three local
closing policies. A close may remove only the obligations belonging
to the local frame, not anything already in the enclosing frame. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (owned withheld noDemandMentions Demand DemandTarget closeWithValue correlatedArrow)
open Yulang.I146.C699.Local.Higher

def CloserPreserves (close : Closer n) : Prop :=
  ∀ (a middle after : State n) (body result : Code n) (ticket : Nat),
    Well a → Ext (newFormal a).2 middle →
    close a.internal.next ticket body middle = some (result,after) → Ext a after

def finishLocal (mid : State n) (slot ticket : Nat) (old : List Nat) : State n :=
  ({mid with active := old, localDemands := withheld slot mid.localDemands} : State n).discharge ticket

theorem owned_only_closing_conserves (a middle : State n) (ticket : Nat)
    (start : Well a) (process : Ext (newFormal a).2 middle) :
    Ext a (finishLocal middle a.internal.next ticket a.active) := by
  have stk : middle.active = a.internal.next :: a.active := process.active
  have scalls : Prefix a.internal.calls middle.internal.calls := process.calls
  have sdemands : Prefix a.localDemands middle.localDemands := process.demands
  have mono : a.internal.next+1 ≤ middle.internal.next := process.next
  refine ⟨by (change a.internal.next ≤ middle.internal.next; omega),rfl,scalls,?_ ,⟨?_,?_⟩⟩
  · obtain ⟨tail,e⟩ := sdemands
    refine ⟨withheld a.internal.next tail,?_⟩
    change withheld a.internal.next middle.localDemands = _
    rw [e,Yulang.I146.C699.Local.withheld_append,prior_head_saved]
    intro c old same
    obtain ⟨j,hj,eq⟩ := start.2 c old
    have before := start.1 j hj
    have eqj : j = a.internal.next := DemandTarget.formal.inj (eq.symm.trans same)
    omega
  · intro j hj
    exact Nat.lt_of_lt_of_le (start.1 j hj) (Nat.le_trans (Nat.le_succ _) mono)
  · intro c belongs
    have ⟨was,no⟩ := (Yulang.I146.C699.Local.withheld_iff a.internal.next middle.localDemands c).mp belongs
    obtain ⟨j,hj,eq⟩ := process.well.2 c was
    rw [stk] at hj
    rcases List.mem_cons.mp hj with rfl|tail
    · exact False.elim (no eq)
    · exact ⟨j,tail,eq⟩

theorem seed_closing_conserves (policy : ClosePolicy n) :
    CloserPreserves (closeSeed policy) := by
  intro a middle after body result ticket start process got
  have stk : middle.active = a.internal.next :: a.active := process.active
  let outward := middle.internal.calls ++ (withheld a.internal.next middle.localDemands).map Demand.call
  by_cases ok : noDemandMentions a.internal.next outward = true
  · exact closing_restores policy a middle after body result ticket start process
      ((seed_plain_route_still_uses_old_check policy _ _ _ _ _ stk ok) ▸ got)
  · have fail : noDemandMentions a.internal.next outward = false := Bool.eq_false_iff.mpr ok
    simp [closeSeed,stk,show noDemandMentions a.internal.next
      (middle.internal.calls ++ (withheld a.internal.next middle.localDemands).map Demand.call) = false from fail] at got
    obtain ⟨_,_,rfl⟩ := got
    exact owned_only_closing_conserves _ _ _ start process

theorem covariant_closing_conserves :
    CloserPreserves (n := n) closeCovariant := by
  intro a mid after body result ticket start process got
  have stk : mid.active = a.internal.next :: a.active := process.active
  cases ordinary : closeSeed closeWithValue a.internal.next ticket body mid with
  | none =>
    simp [closeCovariant,ordinary,stk] at got
    obtain ⟨_,_,rfl⟩ := got
    exact owned_only_closing_conserves _ _ _ start process
  | some ret =>
    simp [closeCovariant,ordinary] at got
    obtain rfl := got
    exact seed_closing_conserves _ _ _ _ _ _ _ start process ordinary

end Yulang.I146.C699.Local.Seed.Covariant
