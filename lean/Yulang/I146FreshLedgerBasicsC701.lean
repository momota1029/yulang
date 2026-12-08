import Yulang.I146BatchCommonReadbackC701
import Yulang.I146CallWalkConservationC701

/-! Basic strict allocation bounds for a lexical closure environment.
The bound is on names, not on whether a type-checker happens to accept
the expression containing them. -/
namespace Yulang.I146.C701.Fresh

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R data joined)
open Yulang.I146.C698.Shared.Assembly.Higher (demand reserve)
open Yulang.I146.C699.Local (Demand localKey assign clipCode finMeet correlatedArrow)
open Yulang.I146.C699.Local.Higher (State Val newFormal allocate)
open Yulang.I146.C699.Local.GroundScope (Below Safe CV TV RV both_safe take_left take_right
  code_mono safe_mono safe_var exact_nil code_pure arrow_bound joined_bound)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I145.C698.Alloc (ty_subst_names row_subst_names)

def CallBound (k : Nat) (c : Call n) : Prop := c.site < k ∧ CV k c.input

def Ledger (st : State n) : Prop :=
  (∀ q ∈ st.internal.calls, CallBound st.internal.next q) ∧
  (∀ q ∈ st.localDemands, CallBound st.internal.next q.call)

inductive ValueBound (k : Nat) : Val n s → Prop where
  | code {c : Code n} : CV k c → ValueBound k (.code c)
  | closure {tag : Nat} {t : Yulang.I141.C675.Resolved s} {captured : List (Val n s)} :
    (∀ x ∈ captured, ValueBound k x) → ValueBound k (.closure tag t captured)

abbrev Environment (k : Nat) (xs : List (Val n s)) := ∀ v ∈ xs, ValueBound k v

theorem bound_mono {j k : Nat} {v : Val n s} (move : j ≤ k) (h : ValueBound j v) :
    ValueBound k v := by
  induction h with
  | code h => exact .code (code_mono move h)
  | closure h ih => exact .closure ih

theorem environment_mono {j k : Nat} {env : List (Val n s)} (move : j ≤ k) (ok : Environment j env) :
    Environment k env := fun v seen => bound_mono move (ok v seen)

theorem env_push {j : Nat} {x : Val n s} {env : List (Val n s)} (V : ValueBound j x) (E : Environment j env) :
    Environment j (x::env) :=
  fun v seen => (List.mem_cons.mp seen).elim (fun same => same.symm ▸ V) (E v)

theorem call_bound_mono {j k : Nat} {c : Call n} (le : j ≤ k) (h : CallBound j c) :
    CallBound k c := ⟨Nat.lt_of_lt_of_le h.1 le,code_mono le h.2⟩

theorem call_bound_avoids_fresh {k : Nat} {q : Call n} (h : CallBound k q) :
    localKey k ∉ codeSlots q.input ∧ q.site ≠ k := by
  refine ⟨?_,Nat.ne_of_lt h.1⟩
  intro contradiction
  have small : k < k := (both_safe h.2.1 h.2.2) (localKey k) contradiction
  exact Nat.lt_irrefl _ small

theorem old_names_exclude_the_new_formal (st : State n) (L : Ledger st) :
    (∀ q ∈ st.internal.calls, localKey st.internal.next ∉ codeSlots q.input) ∧
    (∀ d ∈ st.localDemands, localKey st.internal.next ∉ codeSlots d.call.input) :=
  ⟨fun q seen => (call_bound_avoids_fresh (L.1 q seen)).1,
    fun d seen => (call_bound_avoids_fresh (L.2 d seen)).1⟩

theorem opening_preserves_ledger (st : State n) (L : Ledger st) : Ledger (newFormal st).2 :=
  ⟨fun q h => call_bound_mono (Nat.le_succ _) (L.1 q h),
    fun d h => call_bound_mono (Nat.le_succ _) (L.2 d h)⟩

theorem allocated_code_is_in_scope (st : State n) : CV (allocate st).2.internal.next (allocate st).1 :=
  ⟨safe_var _ _ (Nat.lt_succ_self _),safe_var _ _ (Nat.lt_succ_self _)⟩

theorem fresh_formal_is_in_scope (st : State n) : CV (newFormal st).2.internal.next (newFormal st).1.2 :=
  allocated_code_is_in_scope st

theorem binary_code_bounds {k : Nat} {f : TyTerm (Name (Port n)) → TyTerm (Name (Port n)) →
    TyTerm (Name (Port n))} {a b : Code n}
    (joinNames : typeSlots (f a.ty b.ty) = typeSlots a.ty ++ typeSlots b.ty)
    (A : CV k a) (B : CV k b) : CV k (data f a b) :=
  ⟨by change Safe k (typeSlots (f a.ty b.ty)); rw [joinNames]; exact both_safe A.1 B.1,
    joined_bound A.2 B.2⟩

theorem written_call_type_bounded {k : Nat} {c : Call n} (h : CallBound k c) :
    TV k (demand c) :=
  arrow_bound h.2.1 h.2.2 (safe_var _ _ h.1) (safe_var _ _ h.1)

theorem meet_bounded (k : Nat) (calls : List (Call n)) (all : ∀ q ∈ calls, CallBound k q) :
    TV k (finMeet calls) := by
  induction calls with
  | nil => exact exact_nil _
  | cons a tail ih =>
    exact both_safe (written_call_type_bounded (all a List.mem_cons_self))
      (ih (fun q hit => all q (List.mem_cons.mpr (.inr hit))))

theorem clipping_cannot_invent_future_names {k j : Nat} {calls : List (Call n)} (seen : j < k)
    (all : ∀ q ∈ calls, CallBound k q) : CV k (clipCode j calls) :=
  ⟨both_safe (safe_var _ _ seen) (meet_bounded _ _ all),safe_var _ _ seen⟩

theorem substitution_bound {k : Nat} {c : Code n} (f : Name (Port n) → Code n)
    (old : CV k c) (safe : ∀ x, Below k x → CV k (f x)) :
    CV k (c.subst f) := by
  refine ⟨?_,?_⟩
  · intro x seen
    obtain ⟨root,mem,now⟩ := ty_subst_names c.ty f x seen
    have bound := safe root (old.1 _ mem)
    exact both_safe bound.1 bound.2 x now
  · intro x seen
    obtain ⟨root,mem,now⟩ := row_subst_names c.row f x seen
    exact (safe root (old.2 _ mem)).2 x now

theorem assignment_in_scope {k j : Nat} {code : Code n} (good : CV k code)
    (key : Name (Port n)) (prior : Below k key) : CV k (assign j code key) := by
  unfold assign
  split
  · exact good
  · exact ⟨safe_var _ _ prior,safe_var _ _ prior⟩

theorem correlated_close_is_bounded {k j : Nat} (h : j < k) {calls : List (Call n)}
    (old : ∀ q ∈ calls, CallBound k q) (c : Code n) (body : CV k c) :
    CV k (correlatedArrow j calls c) := by
  have B := clipping_cannot_invent_future_names h old
  have R := substitution_bound _ body (assignment_in_scope (j := j) B)
  exact code_pure (arrow_bound B.1 B.2 R.1 R.2)

end Yulang.I146.C701.Fresh
