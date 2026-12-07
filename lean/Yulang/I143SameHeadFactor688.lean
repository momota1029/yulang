import Yulang.I143StrongFieldResume688

/-! Same-label variant and pair lattices factor through their value
position without touching any authored source. Both directions are
proved via finite observations, including role and shape probes. -/
namespace Yulang.I143.C688.SameHeadFactor
open Common (Ty rowLe Equivalent)
open CommonFinite (ProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (O E probe_eq)

def blend (join : Bool) (a b : Ty) : Ty := if join then .union a b else .inter a b
def flat (join : Bool) (a b : T) : T := if join then .union a b else .inter a b

theorem observe_flat (d : Nat) (b : Bool) (a x : Ty) :
    Common.observeTy d (blend b a x) = flat b (Common.observeTy d a) (Common.observeTy d x) := by
  cases b <;> rfl

theorem variant_step (b : Bool) (k r : Nat) (e : E) (a x : T) (o : O) :
    ProbeAt rowLe r e (flat b (.variant k a) (.variant k x)) o ↔
      ProbeAt rowLe r e (.variant k (flat b a x)) o := by
  rw [probe_eq,probe_eq]
  cases b <;> cases o <;> simp [flat,MaskedProbeStep,and_or_left] <;> grind

theorem pair_step (b : Bool) (r : Nat) (e : E) (a c x y : T) (o : O) :
    ProbeAt rowLe r e (flat b (.pair a c) (.pair x y)) o ↔
      ProbeAt rowLe r e (.pair (flat b a x) (flat b c y)) o := by
  rw [probe_eq,probe_eq]
  cases b <;> cases o <;> simp [flat,MaskedProbeStep]

theorem variants (b : Bool) (k : Nat) (a x : Ty) :
    Equivalent (blend b (Common.variant k a) (Common.variant k x)) (Common.variant k (blend b a x)) := by
  have pe (d r : Nat) (e : E) (o : O) := variant_step b k r e (Common.observeTy d a) (Common.observeTy d x) o
  have eq (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (blend b (Common.variant k a) (Common.variant k x))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (Common.variant k (blend b a x))) o := by
    cases d with
    | zero =>
      rw [observe_flat]
      change ProbeAt rowLe r e (flat b (.variant k .bottom) (.variant k .bottom)) o ↔
        ProbeAt rowLe r e (.variant k .bottom) o
      rw [probe_eq,probe_eq]
      cases b <;> cases o <;> simp [flat,MaskedProbeStep]
    | succ d =>
      rw [observe_flat]
      change ProbeAt rowLe r e (flat b (.variant k (Common.observeTy d a)) (.variant k (Common.observeTy d x))) o ↔
        ProbeAt rowLe r e (.variant k (Common.observeTy d (blend b a x))) o
      rw [observe_flat]
      exact pe d r e o
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (eq d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (eq d r e o).mp h)⟩

theorem pairs (b : Bool) (a c x y : Ty) :
    Equivalent (blend b (Common.pair a c) (Common.pair x y))
      (Common.pair (blend b a x) (blend b c y)) := by
  have eq (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (blend b (Common.pair a c) (Common.pair x y))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (Common.pair (blend b a x) (blend b c y))) o := by
    cases d with
    | zero =>
      rw [observe_flat]
      change ProbeAt rowLe r e (flat b (.pair .bottom .bottom) (.pair .bottom .bottom)) o ↔
        ProbeAt rowLe r e (.pair .bottom .bottom) o
      rw [probe_eq,probe_eq]
      cases b <;> cases o <;> simp [flat,MaskedProbeStep]
    | succ d =>
      rw [observe_flat]
      change ProbeAt rowLe r e (flat b (.pair (Common.observeTy d a) (Common.observeTy d c))
        (.pair (Common.observeTy d x) (Common.observeTy d y))) o ↔
        ProbeAt rowLe r e (.pair (Common.observeTy d (blend b a x)) (Common.observeTy d (blend b c y))) o
      rw [observe_flat,observe_flat]
      exact pair_step _ _ _ _ _ _ _ _
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (eq d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (eq d r e o).mp h)⟩

open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)

def term (isUnion : Bool) (a b : TyTerm α) : TyTerm α :=
  if isUnion then .union a b else .inter a b

def root (isUnion : Bool) : TyTerm α → TyTerm α → TyTerm α
  | .variant k x, .variant l y =>
    if k = l then .variant k (root isUnion x y) else term isUnion (.variant k x) (.variant l y)
  | .pair a b, .pair c d => .pair (root isUnion a c) (root isUnion b d)
  | a, b => term isUnion a b
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; omega

theorem term_eval (isUnion : Bool) (a b : TyTerm α) (e : α → Computation) :
    (term isUnion a b).eval Common.model e =
      blend isUnion (a.eval Common.model e) (b.eval Common.model e) := by cases isUnion <;> rfl

theorem root_exact (j : Bool) (a b : TyTerm α) (e : α → Computation) :
    Equivalent (blend j (a.eval Common.model e) (b.eval Common.model e)) ((root j a b).eval Common.model e) := by
  fun_induction root j a b with
  | case1 x k y ih =>
    refine Common.equivalent_trans (variants j k _ _) ?_
    exact ⟨(Common.common_variant_iff _ _ _).mpr ih.1,(Common.common_variant_iff _ _ _).mpr ih.2⟩
  | case2 k x l y distinct =>
    rw [term_eval]
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  | case3 a b c d ia ib =>
    refine Common.equivalent_trans (pairs j _ _ _ _) ?_
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ia.1,ib.1⟩,
      (Common.common_pair_iff _ _ _ _).mpr ⟨ia.2,ib.2⟩⟩
  | case4 =>
    rw [term_eval]
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

abbrev Tree (α : Type) := TyTerm α

def normalize : Tree α → Tree α
  | .union a b => root true (normalize a) (normalize b)
  | .inter a b => root false (normalize a) (normalize b)
  | .pair a b => .pair (normalize a) (normalize b)
  | .variant k a => .variant k (normalize a)
  | .required k a => .required k (normalize a)
  | .arrow a ri b ro => .arrow (normalize a) ri (normalize b) ro
  | .record k a b => .record k (normalize a) (normalize b)
  | .recordDefault k a b => .recordDefault k (normalize a) (normalize b)
  | a => a
termination_by structural t => t

theorem normalize_exact (t : Tree α) (e : α → Computation) :
    Equivalent (t.eval Common.model e) ((normalize t).eval Common.model e) := by
  induction t with
  | union a b ia ib =>
    exact Common.equivalent_trans
      ⟨Common.common_union_mono ia.1 ib.1,Common.common_union_mono ia.2 ib.2⟩
      (root_exact true _ _ e)
  | inter a b ia ib =>
    exact Common.equivalent_trans
      ⟨Common.common_inter_mono ia.1 ib.1,Common.common_inter_mono ia.2 ib.2⟩
      (root_exact false _ _ e)
  | pair a b ia ib =>
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ia.1,ib.1⟩,
      (Common.common_pair_iff _ _ _ _).mpr ⟨ia.2,ib.2⟩⟩
  | variant l a ia =>
    exact ⟨(Common.common_variant_iff l _ _).mpr ia.1,(Common.common_variant_iff l _ _).mpr ia.2⟩
  | required l a ia =>
    exact ⟨Common.common_record_mono _ ia.1 (Common.subtype_refl _),
      Common.common_record_mono _ ia.2 (Common.subtype_refl _)⟩
  | arrow a ri b ro ia ib =>
    exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨ia.2,Common.rowLe_refl _,ib.1,Common.rowLe_refl _⟩,
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨ia.1,Common.rowLe_refl _,ib.2,Common.rowLe_refl _⟩⟩
  | record k a b ia ib => exact ⟨Common.common_record_mono k ia.1 ib.1,Common.common_record_mono k ia.2 ib.2⟩
  | recordDefault k a b ia ib => exact Common.common_default_congr k ia ib
  | _ => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

end Yulang.I143.C688.SameHeadFactor
