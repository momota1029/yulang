import Yulang.I146RelocationFreshPrefixC701

namespace Yulang.I146.C701.Fresh

open Core.PresenceGeneration (CompTerm)
open Yulang.I146.C698.Shared.Assembly (Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (Demand localKey correlatedArrow closeWithValue close_value_syntax
  owned owned_iff withheld withheld_iff noDemandMentions)
open Yulang.I146.C699.Local.Higher (State Well Ext newFormal closeFormal)
open Yulang.I146.C699.Local.GroundScope (CV safe_var code_pure arrow_bound)
open Yulang.I146.C699.Local.Seed (closeSeed unclippedArrow seed_plain_route_still_uses_old_check)
open Yulang.I146.C699.Local.Seed.Covariant (Closer finishLocal closeCovariant directOrAbsent
  seed_closing_conserves covariant_closing_conserves owned_only_closing_conserves)
open Yulang.I146.C700.ProductCapture (closeProduct product_policy_conserves)
open Yulang.I146.C700.Relocation (closingTrial rewrittenEnd admissibleOuter)

def BoundCloser (close : Closer n) : Prop :=
  ∀ a mid b body value ticket, Well a → Ledger a → Ext (newFormal a).2 mid → Ledger mid →
    CV mid.internal.next body → close a.internal.next ticket body mid = some (value,b) →
    Ext a b ∧ Ledger b ∧ CV b.internal.next value

theorem bounded_close_with_value : ScopedClose (closeWithValue (n := n)) := by
  intro slot k here body code fresh bounded before seen
  rcases close_value_syntax slot here body code seen with ordinary|⟨_,_,rfl⟩
  · exact local_arrow_scoped _ _ _ _ _ fresh bounded before ordinary
  · exact correlated_close_is_bounded fresh bounded _ before

theorem allocated_owned_bounds (a mid : State n) (names : Ledger mid) (c : Call n)
    (mem : c ∈ owned a.internal.next mid.localDemands) : CallBound mid.internal.next c := by
  obtain ⟨d,m,_,rfl⟩ := (owned_iff _ _ _).mp mem
  exact names.2 d m

theorem ledger_after_own_close (mid : State n) (slot ticket : Nat) (stack : List Nat) (L : Ledger mid) :
    Ledger (finishLocal mid slot ticket stack) :=
  ⟨L.1,fun d m => L.2 d ((withheld_iff _ _ _).mp m).1⟩

theorem closure_weakened_without_relocation (a mid : State n) (ticket : Nat) (body : Code n)
    (step : Ext (newFormal a).2 mid) (bounded : Ledger mid) (old : CV mid.internal.next body) :
    CV (finishLocal mid a.internal.next ticket a.active).internal.next
      (correlatedArrow a.internal.next (owned a.internal.next mid.localDemands) body) :=
  correlated_close_is_bounded (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) step.next)
    (allocated_owned_bounds a mid bounded) _ old

theorem seed_mode_bounded : BoundCloser (fun slot ticket body st =>
    closeSeed (n := n) closeWithValue slot ticket body st) := by
  intro a mid b body value ticket good prior step bounded bodyNames ran
  change closeSeed closeWithValue a.internal.next ticket body mid = some (value,b) at ran
  have preserve := seed_closing_conserves closeWithValue a mid b body value ticket good step ran
  have stk : mid.active = a.internal.next :: a.active := step.active
  let outside := mid.internal.calls ++ (withheld a.internal.next mid.localDemands).map Demand.call
  by_cases pass : noDemandMentions a.internal.next outside = true
  · have exact := seed_plain_route_still_uses_old_check closeWithValue a.internal.next ticket body mid a.active stk pass
    have old := formal_closing_scoped closeWithValue bounded_close_with_value _ _ _ _ _ _
      bodyNames bounded step.well (exact ▸ ran)
    exact ⟨preserve,old.1,old.2⟩
  · have no : noDemandMentions a.internal.next outside = false := Bool.eq_false_iff.mpr pass
    simp [closeSeed,stk,show noDemandMentions a.internal.next
      (mid.internal.calls ++ (withheld a.internal.next mid.localDemands).map Demand.call) = false from no] at ran
    obtain ⟨_,rfl,rfl⟩ := ran
    have less := Nat.lt_of_lt_of_le (Nat.lt_succ_self a.internal.next) step.next
    exact ⟨preserve,ledger_after_own_close _ _ _ _ bounded,
      code_pure (arrow_bound (safe_var _ _ less) (safe_var _ _ less) bodyNames.1 bodyNames.2)⟩

theorem covariant_mode_bounded : BoundCloser (closeCovariant (n := n)) := by
  intro a mid b body value ticket good prior step bounded bodyNames ran
  have stk : mid.active = a.internal.next :: a.active := step.active
  cases how : closeSeed closeWithValue a.internal.next ticket body mid with
  | none =>
    simp [closeCovariant,how,stk] at ran
    obtain ⟨_,rfl,rfl⟩ := ran
    exact ⟨owned_only_closing_conserves a mid ticket good step,
      ledger_after_own_close _ _ _ _ bounded,closure_weakened_without_relocation _ _ _ _ step bounded bodyNames⟩
  | some next =>
    simp [closeCovariant,how] at ran
    obtain rfl := ran
    exact seed_mode_bounded _ _ _ _ _ _ good prior step bounded bodyNames how

theorem product_mode_bounded : BoundCloser (closeProduct (n := n)) := by
  intro a mid b body value ticket good prior step bounded bodyNames ran
  have stk : mid.active = a.internal.next :: a.active := step.active
  cases how : closeCovariant a.internal.next ticket body mid with
  | none =>
    simp [closeProduct,how,stk] at ran
    obtain ⟨_,rfl,rfl⟩ := ran
    exact ⟨owned_only_closing_conserves a mid ticket good step,
      ledger_after_own_close _ _ _ _ bounded,closure_weakened_without_relocation _ _ _ _ step bounded bodyNames⟩
  | some next =>
    simp [closeProduct,how] at ran
    obtain rfl := ran
    exact covariant_mode_bounded _ _ _ _ _ _ good prior step bounded bodyNames how

theorem relocation_closer_is_bounded : BoundCloser (closingTrial (n := n)) := by
  intro a mid b body value ticket good prior step bounded bodyNames ran
  have stk : mid.active = a.internal.next :: a.active := step.active
  cases how : closeProduct a.internal.next ticket body mid with
  | none =>
    simp [closingTrial,how,stk] at ran
    obtain ⟨_,_,rfl,rfl⟩ := ran
    exact ⟨rewrite_both_prefixes _ _ _ _ good prior step,
      rewrite_at_one_open_close_is_scoped _ _ _ _ step bounded (allocated_owned_bounds _ _ bounded),
      correlated_close_is_bounded (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) step.next)
        (allocated_owned_bounds _ _ bounded) _ bodyNames⟩
  | some next =>
    simp [closingTrial,how] at ran
    obtain rfl := ran
    exact product_mode_bounded _ _ _ _ _ _ good prior step bounded bodyNames how

end Yulang.I146.C701.Fresh
