import Yulang.I146FreshWalkScopeC701
import Yulang.I146OutwardRelocationTrialC700

/-! Scope proof for the earlier-priorList obligation in the relocation
experiment: a moving suffix cannot change an already allocated demand.
This includes the outward and accumulated local-demand ledgers. -/
namespace Yulang.I146.C701.Fresh

open Yulang.I146.C698.Shared.Assembly (Call Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (Demand owned withheld localKey clipCode assign correlatedArrow withheld_iff owned_iff
  DemandTarget)
open Yulang.I146.C699.Local.Higher (State Well Ext Prefix newFormal prefix_trans)
open Yulang.I146.C699.Local.GroundScope (CV)
open Yulang.I146.C699.Local.Seed.Covariant (finishLocal)
open Yulang.I146.C699.Local.Seed.Covariant (owned_only_closing_conserves)
open Yulang.I146.C700.Relocation (rewire absent_call_unchanged rewrittenEnd replaceDemand)
open Yulang.I145.C696.Readback (codeSlots)

theorem old_results_exclude_the_fresh_slot (a : State n) (h : Ledger a) :
    ∀ q ∈ a.internal.calls, q.site ≠ a.internal.next :=
  fun q seen => (call_bound_avoids_fresh (h.1 q seen)).2

theorem rewire_respects_current_scope {k j : Nat} (current : j < k)
    (inner : List (Call n)) (fits : ∀ c ∈ inner, CallBound k c)
    (q : Call n) (bound : CallBound k q) : CallBound k (rewire j inner q) := by
  have narrowed := clipping_cannot_invent_future_names current fits
  exact ⟨bound.1,substitution_bound _ bound.2 (assignment_in_scope narrowed)⟩

theorem rewrite_keeps_lexical_ownership (j : Nat) (ls : List (Call n)) (d : Demand n) :
    (replaceDemand j ls d).owner = d.owner := rfl

theorem rewrite_only_new_prefix {α : Type} {priorList suffix : List α} (f : α → α)
    (keeps : ∀ x ∈ priorList, f x = x) : (priorList++suffix).map f = priorList ++ suffix.map f := by
  rw [List.map_append]
  have same : priorList.map f = priorList := (List.map_congr_left keeps).trans (List.map_id _)
  rw [same]

theorem rewrite_both_prefixes (a mid : State n) (ticket : Nat) (inner : List (Call n))
    (startWell : Well a) (bounded : Ledger a) (process : Ext (newFormal a).2 mid) :
    Ext a (rewrittenEnd mid a.internal.next ticket a.active inner) := by
  let slot := a.internal.next
  have earlier := owned_only_closing_conserves a mid ticket startWell process
  have oldCall : ∀ q ∈ a.internal.calls, rewire slot inner q = q :=
    fun q m => absent_call_unchanged slot inner q ((old_names_exclude_the_new_formal a bounded).1 q m)
  have oldDemand : ∀ d ∈ a.localDemands, replaceDemand slot inner d = d := by
    intro d seen
    have eq := absent_call_unchanged slot inner d.call ((old_names_exclude_the_new_formal a bounded).2 d seen)
    cases d
    unfold replaceDemand
    rw [eq]
  refine ⟨earlier.next,rfl,?_,?_,⟨earlier.well.1,?_⟩⟩
  · obtain ⟨suffix,seen⟩ := earlier.calls
    refine ⟨suffix.map (rewire slot inner),?_⟩
    change mid.internal.calls.map (rewire slot inner) = _
    have stable : mid.internal.calls = a.internal.calls ++ suffix := seen
    rw [stable,rewrite_only_new_prefix _ oldCall]
  · obtain ⟨suffix,seen⟩ := earlier.demands
    refine ⟨suffix.map (replaceDemand slot inner),?_⟩
    change (withheld slot mid.localDemands).map (replaceDemand slot inner) = _
    have stable : withheld slot mid.localDemands = a.localDemands ++ suffix := seen
    rw [stable,rewrite_only_new_prefix _ oldDemand]
  · intro d hd
    change d ∈ (withheld slot mid.localDemands).map (replaceDemand slot inner) at hd
    obtain ⟨prior,present,rfl⟩ := List.mem_map.mp hd
    exact earlier.well.2 prior present

theorem rewrite_at_one_open_close_is_scoped (a mid : State n) (ticket : Nat) (inner : List (Call n))
    (process : Ext (newFormal a).2 mid) (midLedger : Ledger mid)
    (valid : ∀ q ∈ inner, CallBound mid.internal.next q) :
    Ledger (rewrittenEnd mid a.internal.next ticket a.active inner) := by
  have lt : a.internal.next < mid.internal.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) process.next
  constructor
  · intro c present
    change c ∈ mid.internal.calls.map (rewire a.internal.next inner) at present
    obtain ⟨prior,seen,rfl⟩ := List.mem_map.mp present
    exact rewire_respects_current_scope lt inner valid prior (midLedger.1 prior seen)
  · intro d present
    change d ∈ (withheld a.internal.next mid.localDemands).map (replaceDemand a.internal.next inner) at present
    obtain ⟨prior,seen,rfl⟩ := List.mem_map.mp present
    have old := (withheld_iff _ _ _).mp seen
    exact rewire_respects_current_scope lt inner valid prior.call (midLedger.2 prior old.1)

end Yulang.I146.C701.Fresh
