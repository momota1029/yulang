import Yulang.I143Rectangles681
import Yulang.I143RepeatedPartial680

/-! Exact semantic factorization of an arbitrary upper against a
single source arrow. The context argument is eliminated by a
different meet for each actual DNF branch. The shared type quantified
inside the continuation is not eliminated by this theorem. -/
namespace Yulang.I143.C681.ArgumentProjection

open Common (Ty Row arrow rowLe Subtype)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt
  producerLeAt_iff_probe producerLe_iff_probe)
open Rectangles (T branches branchHolds accepts probe_exact)

def branchMeet : List T → T
  | [] => .top
  | x :: xs => .inter x (branchMeet xs)

theorem meet_at (rank : Nat) (xs : List T) (x : T) :
    ProducerLeAt rowLe rank x (branchMeet xs) ↔ branchHolds rank x xs := by
  induction xs with
  | nil =>
    constructor
    · intro _ v m
      cases m
    · intro _
      apply (producerLeAt_iff_probe rank _ _).mpr
      intro e o h
      cases rank <;> cases o <;> first | exact CommonFinite.probeAt_trivial _ _ | contradiction
  | cons d rest ih =>
    have split : ProducerLeAt rowLe rank x (.inter d (branchMeet rest)) ↔
        ProducerLeAt rowLe rank x d ∧ ProducerLeAt rowLe rank x (branchMeet rest) := by
      simp only [producerLeAt_iff_probe,CommonFinite.probeAt_inter,or_imp,forall_and]
    exact split.trans ((and_congr Iff.rfl ih).trans
      (by simp only [branchHolds,List.mem_cons,or_imp,forall_and,forall_eq]))

private theorem at_refl (rank : Nat) (x : T) : ProducerLeAt rowLe rank x x :=
  (producerLeAt_iff_probe rank _ _).mpr (fun _ _ h => h)

private theorem at_trans (rank : Nat) {x y z : T}
    (h : ProducerLeAt rowLe rank x y) (g : ProducerLeAt rowLe rank y z) :
    ProducerLeAt rowLe rank x z :=
  (producerLeAt_iff_probe rank _ _).mpr (fun e o seen =>
    (producerLeAt_iff_probe rank _ _).mp h e o ((producerLeAt_iff_probe rank _ _).mp g e o seen))

theorem branch_forces (target domain : T) (rank : Nat) :
    (∀ e : CommonFinite.Environment Row, ∀ name,
      ProbeAt rowLe (rank+1) e target (.arrowArgument name) →
      ProducerLeAt rowLe rank (e.types name) domain) ↔
        ∀ C ∈ branches target, ProducerLeAt rowLe rank (branchMeet C) domain := by
  constructor
  · intro tests C found
    let e : CommonFinite.Environment Row := ⟨fun _ => branchMeet C,fun _ => []⟩
    have vis := (probe_exact target rank e 0).mpr
      ⟨C,found,(meet_at rank C _).mp (at_refl rank _)⟩
    exact tests e 0 vis
  · intro all e name seen
    obtain ⟨C,found,demand⟩ := (probe_exact target rank e name).mp seen
    exact at_trans rank ((meet_at rank C _).mpr demand) (all C found)

theorem observeArrow (depth : Nat) (A R : Ty) (ri ro : Row) :
    Common.observeTy (depth+1) (arrow A ri R ro) =
      .arrow (Common.observeTy depth A) ri (Common.observeTy depth R) ro := by
  rfl

def guards (U A : Ty) : Prop :=
  ∀ depth rank, ∀ C ∈ branches (Common.observeTy (depth+1) U),
    ProducerLeAt rowLe rank (branchMeet C) (Common.observeTy depth A)

/-- Factoring a real Common subtype check: the first conjunct depends
only on the fixed rows and output, even when U is a closed regular
block. The second keeps the exact demands of every DNF branch. -/
theorem outer_exact (U A R : Ty) (ri ro : Row) :
    Subtype (arrow A ri R ro) U ↔ Subtype (arrow .top ri R ro) U ∧ guards U A := by
  constructor
  · intro whole
    have loosen : Subtype (arrow .top ri R ro) (arrow A ri R ro) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨CommonEffectTypeNormalisation.subtype_top _,Common.rowLe_refl _,
         Common.subtype_refl _,Common.rowLe_refl _⟩
    refine ⟨Common.subtype_trans loosen whole,?_⟩
    intro depth rank
    apply (branch_forces (Common.observeTy (depth+1) U) (Common.observeTy depth A) rank).mp
    intro e name seen
    have toSource := (producerLe_iff_probe _ _).mp (whole (depth+1))
      (rank+1) e (.arrowArgument name) seen
    rw [observeArrow] at toSource
    exact (producerLeAt_iff_probe rank _ _).mpr toSource
  · rintro ⟨fixed,guardsFound⟩ depth
    cases depth with
    | zero =>
      exact fixed 0
    | succ depth =>
      apply (producerLe_iff_probe _ _).mpr
      intro rank e obs seen
      have base := (producerLe_iff_probe _ _).mp (fixed (depth+1)) rank e obs seen
      rw [observeArrow] at base ⊢
      cases rank with
      | zero =>
        cases obs <;> exact base
      | succ rank =>
        cases obs <;> try exact base
        case arrowArgument name =>
          exact (producerLeAt_iff_probe rank _ _).mp
            ((branch_forces _ _ rank).mpr (guardsFound depth rank) e name seen)

open Yulang.I143.C680
open Yulang.I143.C679.NoFiniteProbes (edge inner)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

def knownDomain (a : Ty) : Ty := edge (inner a) .bottom

/-- This is equivalent to actual typing of the unannotated handler
used as a counterexample in C680, with no assumption on the concrete
upper. It does not assert that the final conjunct can be decided. -/
theorem real_condition (key : Nat) (out : Computation) :
    Declarative (FreeAxisFamily.input key 0 1) out ↔
      Subtype (arrow .top Common.rowEmpty FreeAxisFamily.unitTy (FreeAxisFamily.row key)) out.1 ∧
        ∀ a, guards out.1 (knownDomain a) := by
  rw [RepeatedPartial.actual_repeated]
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · exact ((outer_exact _ (knownDomain .top) _ _ _).mp (all .top)).1
    · intro a
      exact ((outer_exact _ (knownDomain a) _ _ _).mp (all a)).2
  · rintro ⟨left,right⟩ a
    exact (outer_exact _ (knownDomain a) _ _ _).mpr ⟨left,right a⟩

end Yulang.I143.C681.ArgumentProjection
