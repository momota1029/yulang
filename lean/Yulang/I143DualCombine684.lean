import Yulang.I143DualEnvelope684

/-! Closed-profile lattice closure; mandatory and optional are normalized
separately. The two resulting payloads need not be the same. -/
namespace Yulang.I143.C684.DualCombine
open Common (Ty Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open C683.OpenMeet (blend)
open C683.OpenOverlap (overlap mem_overlap)
open SplitChannels (mask_inter)
open OptionalOnly (mask_union)

def active (join opt : Bool) (a b : List Nat) : List Nat :=
  if join != opt then overlap a b else a ++ b

def combineTy (join : Bool) (a b : Ty) : Ty :=
  if join then .union a b else .inter a b

def combineT (join : Bool) (a b : T) : T :=
  if join then .union a b else .inter a b

def pack {A : Type} (op : A → A → A) (a b : Bool → List Nat) (p q : Bool → Nat → A) :
    Bool → Nat → A :=
  fun opt => blend op (a opt) (b opt) (p opt) (q opt)

private theorem left_below (p q : Ty) : Subtype p (.union p q) :=
  ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1
private theorem right_below (p q : Ty) : Subtype q (.union p q) :=
  ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).2
private theorem below_left (p q : Ty) : Subtype (.inter p q) p :=
  ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1
private theorem below_right (p q : Ty) : Subtype (.inter p q) q :=
  ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2

theorem coherent (join : Bool) (a b : Bool → List Nat) (p q : Bool → Nat → Ty)
    (fp : DualChannels.Coherent p (a false) (a true)) (fq : DualChannels.Coherent q (b false) (b true)) :
    DualChannels.Coherent (pack (combineTy join) a b p q)
      (active join false (a false) (b false)) (active join true (a true) (b true)) := by
  intro l m c
  cases join
  · have hm : l ∈ a false ∨ l ∈ b false := List.mem_append.mp m
    have hc : l ∈ a true ∧ l ∈ b true := (mem_overlap _ _ _).mp c
    by_cases ma : l ∈ a false <;> by_cases mb : l ∈ b false
    · simpa [pack,blend,combineTy,ma,mb,hc.1,hc.2] using Common.common_inter_mono (fp l ma hc.1) (fq l mb hc.2)
    · simpa [pack,blend,combineTy,ma,mb,hc.1,hc.2] using
        Common.subtype_trans (below_left (p true l) (q true l)) (fp l ma hc.1)
    · simpa [pack,blend,combineTy,ma,mb,hc.1,hc.2] using
        Common.subtype_trans (below_right (p true l) (q true l)) (fq l mb hc.2)
    · exact False.elim (hm.elim ma mb)
  · have hm : l ∈ a false ∧ l ∈ b false := (mem_overlap _ _ _).mp m
    have hc : l ∈ a true ∨ l ∈ b true := List.mem_append.mp c
    by_cases ca : l ∈ a true <;> by_cases cb : l ∈ b true
    · simpa [pack,blend,combineTy,hm.1,hm.2,ca,cb] using Common.common_union_mono (fp l hm.1 ca) (fq l hm.2 cb)
    · simpa [pack,blend,combineTy,hm.1,hm.2,ca,cb] using
        Common.subtype_trans (fp l hm.1 ca) (left_below (p false l) (q false l))
    · simpa [pack,blend,combineTy,hm.1,hm.2,ca,cb] using
        Common.subtype_trans (fq l hm.2 cb) (right_below (p false l) (q false l))
    · exact False.elim (hc.elim ca cb)

private theorem agreement (m c : List Nat) (p q : Bool → Nat → T) (r : Nat) (e : E) (h : List Nat) (o : O)
    (point : ∀ opt l, SplitChannels.Tracks m c opt l → ∀ o, ProbeAt rowLe r e (p opt l) o ↔ ProbeAt rowLe r e (q opt l) o) :
    MaskedProbeAt rowLe r e h (DualChannels.surface p m c) o ↔
      MaskedProbeAt rowLe r e h (DualChannels.surface q m c) o := by
  unfold DualChannels.surface
  rw [mask_inter,mask_inter,mask_union,mask_union]
  exact or_congr
    (C683.WidthUnionView.mask_agree false m m (fun _ => Iff.rfl) (p false) (q false) r e h o (point false))
    (and_congr (C683.WidthUnionView.mask_agree true c c (fun _ => Iff.rfl) (p true) (q true) r e h o
      (point true)) Iff.rfl)

private theorem combine_false (x y : T) : combineT false x y = .inter x y := rfl
private theorem combine_true (x y : T) : combineT true x y = .union x y := rfl

private theorem other_profile (p : Bool → Nat → T) (m c : List Nat) (r : Nat) (e : E) (h : List Nat)
    (o : O) (off : ∀ opt l x, o ≠ C682.FieldChannels.wrap opt l x) :
    MaskedProbeAt rowLe r e h (DualChannels.surface p m c) o ↔
      MaskedProbeAt rowLe r e h .exactEmpty o := by
  cases o
  case field l x => exact False.elim (off false l x rfl)
  case optional l x => exact False.elim (off true l x rfl)
  all_goals cases r <;> cases m <;> cases c <;>
    simp [DualChannels.surface,C683.WidthTable.flat,MaskedProbeAt,MaskedProbeStep]

set_option maxHeartbeats 2000000 in
theorem mask_exact (join : Bool) (a b : Bool → List Nat) (p q : Bool → Nat → T)
    (r : Nat) (e : E) (h : List Nat) (o : O)
    (fp : DualChannels.Fit p (a false) (a true) r) (fq : DualChannels.Fit q (b false) (b true) r)
    (fz : DualChannels.Fit (pack (combineT join) a b p q)
      (active join false (a false) (b false)) (active join true (a true) (b true)) r) :
    MaskedProbeAt rowLe r e h
      (combineT join (DualChannels.surface p (a false) (a true)) (DualChannels.surface q (b false) (b true))) o ↔
    MaskedProbeAt rowLe r e h
      (DualChannels.surface (pack (combineT join) a b p q)
        (active join false (a false) (b false)) (active join true (a true) (b true))) o := by
  rcases Classical.em (∃ opt l x, o = C682.FieldChannels.wrap opt l x) with ⟨opt,l,x,rfl⟩ | off
  · cases opt with
    | false =>
      simp [C682.FieldChannels.wrap]
      cases join
      · rw [combine_false,mask_inter,DualChannels.field_mask,DualChannels.field_mask,DualChannels.field_mask]
        by_cases ma : l ∈ a false <;> by_cases mb : l ∈ b false <;>
          simp [active,pack,blend,combineT,ma,mb,CommonFinite.probeAt_inter] <;> grind
      · rw [combine_true,mask_union,DualChannels.field_mask,DualChannels.field_mask,DualChannels.field_mask]
        by_cases ma : l ∈ a false <;> by_cases mb : l ∈ b false <;>
          simp [active,pack,blend,combineT,mem_overlap,ma,mb,CommonFinite.probeAt_union] <;> grind
    | true =>
      simp [C682.FieldChannels.wrap]
      cases join
      · rw [combine_false,mask_inter,DualChannels.optional_mask _ _ _ _ _ fp,
          DualChannels.optional_mask _ _ _ _ _ fq,DualChannels.optional_mask _ _ _ _ _ fz]
        by_cases ma : l ∈ a true <;> by_cases mb : l ∈ b true <;> by_cases hit : l ∈ h <;>
          simp [active,pack,blend,combineT,mem_overlap,ma,mb,hit,profile,CommonFinite.probeAt_inter] <;> grind
      · rw [combine_true,mask_union,DualChannels.optional_mask _ _ _ _ _ fp,
          DualChannels.optional_mask _ _ _ _ _ fq,DualChannels.optional_mask _ _ _ _ _ fz]
        by_cases ma : l ∈ a true <;> by_cases mb : l ∈ b true <;> by_cases hit : l ∈ h <;>
          simp [active,pack,blend,combineT,ma,mb,hit,profile,CommonFinite.probeAt_union] <;> grind
  · have away (opt : Bool) (l : Nat) (x : O) : o ≠ C682.FieldChannels.wrap opt l x :=
      fun eq => off ⟨opt,l,x,eq⟩
    cases join
    · rw [combine_false,mask_inter,other_profile _ _ _ _ _ _ _ away,other_profile _ _ _ _ _ _ _ away,
        other_profile _ _ _ _ _ _ _ away]
      simp
    · rw [combine_true,mask_union,other_profile _ _ _ _ _ _ _ away,other_profile _ _ _ _ _ _ _ away,
        other_profile _ _ _ _ _ _ _ away]
      simp

theorem concrete_exact (join : Bool) (a b : Bool → List Nat) (p q : Bool → Nat → Ty)
    (fp : DualChannels.Coherent p (a false) (a true)) (fq : DualChannels.Coherent q (b false) (b true)) :
    Common.Equivalent
      (combineTy join (DualChannels.concrete p (a false) (a true))
        (DualChannels.concrete q (b false) (b true)))
      (DualChannels.concrete (pack (combineTy join) a b p q)
        (active join false (a false) (b false)) (active join true (a true) (b true))) := by
  let m := active join false (a false) (b false)
  let c := active join true (a true) (b true)
  have observe_op d (x y : Ty) : Common.observeTy d (combineTy join x y) =
      combineT join (Common.observeTy d x) (Common.observeTy d y) := by cases join <;> rfl
  have observe_pack d :
      (fun opt l => Common.observeTy d (pack (combineTy join) a b p q opt l)) =
        pack (combineT join) a b (fun opt l => Common.observeTy d (p opt l))
          (fun opt l => Common.observeTy d (q opt l)) := by
    funext opt l
    by_cases ma : l ∈ a opt <;> by_cases mb : l ∈ b opt <;>
      simp [pack,blend,ma,mb,observe_op]
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (combineTy join (DualChannels.concrete p (a false) (a true))
        (DualChannels.concrete q (b false) (b true)))) o ↔
      ProbeAt rowLe r e (Common.observeTy d (DualChannels.concrete (pack (combineTy join) a b p q) m c)) o := by
    rw [observe_op]
    cases d with
    | zero =>
      simp only [DualChannels.observe_zero]
      let z : Bool → Nat → T := pack (combineT join) a b (fun _ _ => .bottom) (fun _ _ => .bottom)
      have every (opt : Bool) (l : Nat) (x : O) : ProbeAt rowLe r e (z opt l) x := by
        cases join <;> by_cases ma : l ∈ a opt <;> by_cases mb : l ∈ b opt <;>
          simp [z,pack,blend,combineT,ma,mb,CommonFinite.probeAt_bottom,CommonFinite.probeAt_union,CommonFinite.probeAt_inter]
      have fits : DualChannels.Fit z m c r := by
        intro l hm hc en x _
        cases join <;> by_cases ma : l ∈ a true <;> by_cases mb : l ∈ b true <;>
          simp [z,pack,blend,combineT,ma,mb,CommonFinite.probeAt_bottom,CommonFinite.probeAt_union,CommonFinite.probeAt_inter]
      have u := mask_exact join a b (fun _ _ => .bottom) (fun _ _ => .bottom) r e [] o
        (DualChannels.fit_constant _ _ _ _) (DualChannels.fit_constant _ _ _ _) fits
      have v := agreement m c z (fun _ _ => .bottom) r e [] o
        (fun opt l _ x => ⟨fun _ => CommonFinite.probeAt_bottom _ _,fun _ => every opt l x⟩)
      cases r <;> exact u.trans v
    | succ d =>
      simp only [DualChannels.observe_succ]
      have fit := DualChannels.fit_observed d r _ m c (coherent join a b p q fp fq)
      rw [observe_pack] at fit ⊢
      have u := mask_exact join a b (fun opt l => Common.observeTy d (p opt l))
        (fun opt l => Common.observeTy d (q opt l)) r e [] o
        (DualChannels.fit_observed d r _ _ _ fp) (DualChannels.fit_observed d r _ _ _ fq) fit
      cases r <;> exact u
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C684.DualCombine
