import Yulang.I145TailActualSourceC697
import Yulang.I145SurfaceCheckC697

/-! C697's fixed-scope operation names and handler-visible heads are
different atoms. The latter are the entire resolved-id zero-weight slice
of the Common carrier, not a newly printed type constructor. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Common CommonSignedRows
open Yulang.I145.C697.Tail (allHandled residual_iff_join)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)

inductive Name (α : Type) where
  | param (name : α)
  | operation (key : Nat)
  | visible (key : Nat)
  deriving DecidableEq, Repr

def decode (arity : Nat) (p : α → Computation) : Name α → Computation
  | .param a => p a
  | .operation key => (.base .unit,(commonAlgebra arity).head key)
  | .visible key => (.base .unit,allHandled [key])

def heads (keys : List Nat) : RowTerm (Name α) :=
  keys.foldr (fun key rest => .join (.var (.visible key)) rest) .empty

def extend (keys : List Nat) (tail : RowTerm (Name α)) : RowTerm (Name α) :=
  .join (heads keys) tail

theorem visible_member (key : Nat) (p : Occurrence) :
    allHandled [key] p ↔ p.1 = key ∧ ∀ w ∈ p.2, w = 0 := by
  simp [allHandled,Capturable]

theorem captureHead_union (keys : List Nat) (key : Nat) :
    allHandled (key::keys) = rowJoin (allHandled [key]) (allHandled keys) := by
  funext p
  apply propext
  simp only [allHandled,Capturable,rowJoin,List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun ⟨h,w⟩ => h.elim (fun x => .inl ⟨x,w⟩) (fun x => .inr ⟨x,w⟩),
    fun h => h.elim (fun ⟨x,w⟩ => ⟨.inl x,w⟩) (fun ⟨x,w⟩ => ⟨.inr x,w⟩)⟩

theorem heads_eval (keys : List Nat) (arity : Nat) (p : α → Computation) :
    (heads keys).eval model (decode arity p) = allHandled keys := by
  induction keys with
  | nil => exact funext (fun _ => propext ⟨False.elim,fun h => by cases h.1⟩)
  | cons k ks ih =>
    change rowJoin (allHandled [k]) ((heads ks).eval model (decode arity p)) = _
    rw [ih,← captureHead_union ks k]

theorem extend_eval (keys : List Nat) (tail : RowTerm (Name α)) (arity : Nat) (p : α → Computation) :
    (extend keys tail).eval model (decode arity p) =
      rowJoin (allHandled keys) (tail.eval model (decode arity p)) := by
  change rowJoin ((heads keys).eval model (decode arity p)) _ = _
  rw [heads_eval]

theorem shared_tail_exact (keys : List Nat) (r q : Row) :
    rowLe (commonResidual keys r) q ↔
      ∃ e, rowLe r (rowJoin (allHandled keys) e) ∧ rowLe e q := by
  constructor
  · intro h
    exact ⟨commonResidual keys r,(residual_iff_join _ _ _).mp (rowLe_refl _),h⟩
  · rintro ⟨e,input,output⟩
    exact rowLe_trans ((residual_iff_join _ _ _).mpr input) output

theorem shared_tail_with_arms (keys : List Nat) (r arms q : Row) :
    rowLe (rowJoin (commonResidual keys r) arms) q ↔
      ∃ e, rowLe r (rowJoin (allHandled keys) e) ∧ rowLe (rowJoin e arms) q := by
  constructor
  · intro all
    exact ⟨commonResidual keys r,(residual_iff_join _ _ _).mp (rowLe_refl _),all⟩
  · rintro ⟨e,input,output⟩ j h
    exact output j (h.imp (((residual_iff_join _ _ _).mpr input) j) id)

theorem residual_distributes (keys : List Nat) (r s : Row) :
    commonResidual keys (rowJoin r s) =
      rowJoin (commonResidual keys r) (commonResidual keys s) := by
  funext j
  apply propext
  exact ⟨fun ⟨x,n⟩ => x.elim (fun m => .inl ⟨m,n⟩) (fun m => .inr ⟨m,n⟩),
    fun x => x.elim (fun ⟨m,n⟩ => ⟨.inl m,n⟩) (fun ⟨m,n⟩ => ⟨.inr m,n⟩)⟩

theorem once_saturated (keys : List Nat) (r : Row) :
    commonResidual keys (rowJoin (allHandled keys) r) = commonResidual keys r := by
  funext j
  apply propext
  exact ⟨fun ⟨h,n⟩ => ⟨h.elim (fun c => (n c).elim) id,n⟩, fun ⟨h,n⟩ => ⟨.inr h,n⟩⟩

theorem protected_not_visible (key : Nat) (p : Occurrence) (w : Int)
    (has : w ∈ p.2) (nonzero : w ≠ 0) : ¬ allHandled [key] p :=
  fun h => nonzero ((visible_member key p).mp h |>.2 w has)

theorem known_key_still_distinct (key other : Nat) (why : other ≠ key) (weights : List Int) :
    ¬ allHandled [key] (other,weights) :=
  fun h => why ((visible_member key _).mp h |>.1)

theorem all_lengths_visible (arity key : Nat) :
    allHandled [key] (Yulang.I145.C697.Tail.extraRank arity key) := by
  apply (visible_member _ _).mpr
  exact ⟨rfl,fun _ m => (List.eq_of_mem_replicate m)⟩

theorem raw_head_subset (arity key : Nat) : rowLe ((commonAlgebra arity).head key) (allHandled [key]) := by
  rintro p ⟨o,h,rfl⟩
  obtain rfl := List.mem_singleton.mp h
  exact (encode_capturable_iff _ _).mpr ⟨List.mem_cons_self,fun _ => rfl⟩

end Yulang.I146.C698.Shared
