import Yulang.I146GuardLedgerScopeC702

/-! The actual closure modes may rewire only the input of an outward
demand. The result-site identities are unchanged, even within the
new suffix. This discharges the independent ownership contract. -/
namespace Yulang.I146.C702.Guard

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared.Assembly (Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (Demand owned withheld noDemandMentions closeWithValue)
open Yulang.I146.C699.Local.Higher (ClosePolicy closeFormal Val Well)
open Yulang.I146.C699.Local.Seed (closeSeed)
open Yulang.I146.C699.Local.Seed.Covariant (Closer closeCovariant)
open Yulang.I146.C700.ProductCapture (closeProduct)
open Yulang.I146.C700.Relocation (closingTrial rewrittenEnd snapshot_keeps_result_sites)
open Yulang.I146.C701.Fresh
open Yulang.I146.C701.Joint (signed_call_keeps_prefix signed_call_stays_scoped)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C699.Local.GroundScope (CV)
abbrev CoreState := Yulang.I146.C699.Local.Higher.State

def issuedView (a : CoreState n) : Nat × List Nat := (a.internal.next,a.internal.calls.map Call.site)

def KeepsView (walk : Closer n) : Prop :=
  ∀ slot ticket (c out : Code n) a b, walk slot ticket c a = some (out,b) → issuedView b = issuedView a

theorem view_determines_ownership {a b : CoreState n} (eq : issuedView b = issuedView a) (i : Nat) :
    ownsSite a.internal i = true ↔ ownsSite b.internal i = true := by
  simp only [owns_iff_issued]
  have m (st : CoreState n) : (∃ q ∈ st.internal.calls, q.site = i) ↔
        i ∈ (issuedView st).2 := by
    change (∃ q ∈ st.internal.calls, q.site = i) ↔ i ∈ st.internal.calls.map Call.site
    exact List.mem_map.symm
  have next : b.internal.next = a.internal.next := congrArg Prod.fst eq
  rw [next,m a,m b,eq]

theorem keeps_view_preserves_original_owners {walk : Closer n} (h : KeepsView walk) : StillOwns walk := by
  intro slot ticket c out a b got i found
  exact (view_determines_ownership (h _ _ _ _ _ _ got) i).mp found

theorem close_formal_keeps_view (f : ClosePolicy n) : KeepsView (closeFormal f) := by
  intro slot ticket body out st fin ran
  cases h : st.active with
  | nil => simp [closeFormal,h] at ran
  | cons cur tail =>
    simp only [closeFormal,h] at ran
    split at ran
    · cases ran
    · split at ran
      · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨got,_,rfl,rfl⟩ := ran
        rfl
      · cases ran

theorem close_seed_keeps_view (f : ClosePolicy n) : KeepsView (closeSeed f) := by
  intro slot ticket body out st fin ran
  cases h : st.active with
  | nil => simp [closeSeed,h] at ran
  | cons cur tail =>
    simp only [closeSeed,h] at ran
    split at ran
    · cases ran
    · split at ran
      · exact close_formal_keeps_view f _ _ _ _ _ _ ran
      · split at ran
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
          rfl
        · cases ran

theorem close_covariant_keeps_view : KeepsView (closeCovariant (n := n)) := by
  intro slot ticket body out st fin ran
  cases old : closeSeed closeWithValue slot ticket body st with
  | some v =>
    have same : some v = some (out,fin) := by simpa [closeCovariant,old] using ran
    obtain rfl := Option.some.inj same
    exact close_seed_keeps_view closeWithValue _ _ _ _ _ _ old
  | none =>
    cases h : st.active with
    | nil => simp [closeCovariant,old,h] at ran
    | cons cur tail =>
      simp only [closeCovariant,old,Option.orElse_none,h] at ran
      split at ran
      · cases ran
      · split at ran
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
          rfl
        · cases ran

theorem close_product_keeps_view : KeepsView (closeProduct (n := n)) := by
  intro slot ticket body out st fin ran
  cases old : closeCovariant slot ticket body st with
  | some v =>
    have same : some v = some (out,fin) := by simpa [closeProduct,old] using ran
    obtain rfl := Option.some.inj same
    exact close_covariant_keeps_view _ _ _ _ _ _ old
  | none =>
    cases h : st.active with
    | nil => simp [closeProduct,old,h] at ran
    | cons cur tail =>
      simp only [closeProduct,old,Option.orElse_none,h] at ran
      split at ran
      · cases ran
      · split at ran
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
          rfl
        · cases ran

theorem actual_closer_keeps_every_result_name : KeepsView (closingTrial (n := n)) := by
  intro slot ticket body out st fin ran
  cases old : closeProduct slot ticket body st with
  | some v =>
    have same : some v = some (out,fin) := by simpa [closingTrial,old] using ran
    obtain rfl := Option.some.inj same
    exact close_product_keeps_view _ _ _ _ _ _ old
  | none =>
    cases h : st.active with
    | nil => simp [closingTrial,old,h] at ran
    | cons cur tail =>
      simp only [closingTrial,old,Option.orElse_none,h] at ran
      split at ran
      · cases ran
      · split at ran
        · split at ran
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
            exact congrArg (fun seq => (st.internal.next,seq)) (snapshot_keeps_result_sites _ _ _ _ _)
          · cases ran
        · cases ran

theorem actual_guard_walk_invariants (ds : Declarations Empty) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a.core → SoundLedger a → Environment a.core.internal.next env →
      scan ds closingTrial signedCall fuel env t a = some (v,b) →
        Progress a b ∧ SoundLedger b ∧ ValueBound b.core.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a.core → SoundLedger a → ValueBound a.core.internal.next t →
      materialize ds closingTrial signedCall fuel t a = some (c,b) →
        Progress a b ∧ SoundLedger b ∧ CV b.core.internal.next c) :=
  guard_walk_preserves_owned_prefixes ds closingTrial relocation_closer_is_bounded
    (keeps_view_preserves_original_owners actual_closer_keeps_every_result_name)
    signedCall signed_call_keeps_prefix signed_call_stays_scoped fuel

end Yulang.I146.C702.Guard
