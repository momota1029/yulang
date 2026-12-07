import Yulang.I143UniversalContext684

/-! Independent coherent payloads in mandatory and optional channels. -/
namespace Yulang.I143.C684.DualChannels
open Common (Ty rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open Yulang.I143.C682
open C683.WidthTable (flat profile)
open SplitChannels (Tracks mask_inter)
open OptionalOnly (mask_union)

def surface (p : Bool → Nat → T) (m c : List Nat) : T :=
  .inter (flat false (p false) m) (.union (flat true (p true) c) .exactEmpty)

def concrete (p : Bool → Nat → Ty) (m c : List Nat) : Ty :=
  .inter (C683.WidthTable.concrete false (p false) m)
    (.union (C683.WidthTable.concrete true (p true) c) Common.exactEmpty)

def Fit (p : Bool → Nat → T) (m c : List Nat) (r : Nat) : Prop :=
  ∀ l ∈ m, l ∈ c → ∀ e o, ProbeAt rowLe r e (p false l) o → ProbeAt rowLe r e (p true l) o

def Coherent (p : Bool → Nat → Ty) (m c : List Nat) : Prop :=
  ∀ l ∈ m, l ∈ c → Common.Subtype (p true l) (p false l)

theorem fit_constant (p : Nat → T) (m c : List Nat) (r : Nat) :
    Fit (fun _ => p) m c r := fun _ _ _ _ _ h => h

theorem observe_zero (p : Bool → Nat → Ty) (m c : List Nat) :
    Common.observeTy 0 (concrete p m c) = surface (fun _ _ => .bottom) m c := by
  unfold concrete surface
  change CommonFinite.Ty.inter (Common.observeTy 0 (C683.WidthTable.concrete false (p false) m))
    (.union (Common.observeTy 0 (C683.WidthTable.concrete true (p true) c)) .exactEmpty) = _
  rw [C683.WidthTable.observe_zero,C683.WidthTable.observe_zero]

theorem observe_succ (d : Nat) (p : Bool → Nat → Ty) (m c : List Nat) :
    Common.observeTy (d+1) (concrete p m c) = surface (fun opt l => Common.observeTy d (p opt l)) m c := by
  unfold concrete surface
  change CommonFinite.Ty.inter (Common.observeTy (d+1) (C683.WidthTable.concrete false (p false) m))
    (.union (Common.observeTy (d+1) (C683.WidthTable.concrete true (p true) c)) .exactEmpty) = _
  rw [C683.WidthTable.observe_succ,C683.WidthTable.observe_succ]

theorem fit_observed (d r : Nat) (p : Bool → Nat → Ty) (m c : List Nat)
    (fit : Coherent p m c) :
    Fit (fun opt l => Common.observeTy d (p opt l)) m c r := by
  intro l hm hc e o h
  exact (producerLeAt_iff_probe _ _ _).mp (fit l hm hc d r) e o h

theorem field_mask (p : Bool → Nat → T) (m c : List Nat)
    (l r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (surface p m c) (.field l o) ↔
      (l ∈ m ∧ l ∉ h) ∧ ProbeAt rowLe r e (p false l) o := by
  unfold surface
  rw [mask_inter,mask_union,C683.WidthTable.field_mask,C683.WidthTable.field_mask]
  have no : ¬ MaskedProbeAt rowLe r e h .exactEmpty (.field l o) := by
    cases r <;> simp [MaskedProbeAt,MaskedProbeStep]
  simp [no]

theorem optional_mask (p : Bool → Nat → T) (m c : List Nat)
    (l r : Nat) (fit : Fit p m c r) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (surface p m c) (.optional l o) ↔
      profile true c l h (ProbeAt rowLe r e (p true l) o) o := by
  unfold surface
  rw [mask_inter,mask_union,C683.WidthTable.optional_mask,C683.WidthTable.optional_mask]
  have ex : MaskedProbeAt rowLe r e h .exactEmpty (.optional l o) ↔
      l ∉ h ∨ o = .trivial := by
    cases r <;> simp [MaskedProbeAt,MaskedProbeStep]
  rw [ex]
  by_cases mc : l ∈ c <;> by_cases mm : l ∈ m <;> by_cases mh : l ∈ h <;>
    simp [profile,mc,mm,mh] <;> grind [Fit]

theorem channel (p : Bool → Nat → T) (m c : List Nat) (l r : Nat) (fit : Fit p m c r)
    (e : E) (opt : Bool) (o : O) (act : Tracks m c opt l) :
    ProbeAt rowLe r e (surface p m c) (FieldChannels.wrap opt l o) ↔
      ProbeAt rowLe r e (p opt l) o := by
  cases opt
  · have h := field_mask p m c l r e [] o
    have mem : l ∈ m := act
    simp only [mem,List.not_mem_nil,not_false_eq_true,and_true,true_and] at h
    cases r <;> exact h
  · have h := optional_mask p m c l r fit e [] o
    have mem : l ∈ c := act
    simp only [profile,mem,List.not_mem_nil,not_false_eq_true,true_and,not_true_eq_false,false_and,false_or] at h
    have h' := h.trans ⟨fun a => a.elim id (fun q => q ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
    cases r <;> exact h'

theorem off_channel (p q : Bool → Nat → T) (m c : List Nat)
    (l r : Nat) (fp : Fit p m c r) (fq : Fit q m c r) (e : E) (opt : Bool) (o : O)
    (act : ¬ Tracks m c opt l) :
    ProbeAt rowLe r e (surface p m c) (FieldChannels.wrap opt l o) ↔
      ProbeAt rowLe r e (surface q m c) (FieldChannels.wrap opt l o) := by
  cases opt
  · have a := field_mask p m c l r e [] o
    have b := field_mask q m c l r e [] o
    have mem : l ∉ m := act
    simp only [mem,false_and] at a b
    cases r <;> exact a.trans b.symm
  · have a := optional_mask p m c l r fp e [] o
    have b := optional_mask q m c l r fq e [] o
    have mem : l ∉ c := act
    simp only [profile,mem,List.not_mem_nil,not_false_eq_true,false_and,true_and,false_or,true_or] at a b
    cases r <;> exact a.trans b.symm

theorem other (p q : Bool → Nat → T) (m c : List Nat) (r : Nat) (e : E) (o : O)
    (off : ∀ opt l sub, o ≠ FieldChannels.wrap opt l sub) :
    ProbeAt rowLe r e (surface p m c) o ↔ ProbeAt rowLe r e (surface q m c) o := by
  unfold surface
  rw [CommonFinite.probeAt_inter,CommonFinite.probeAt_inter,CommonFinite.probeAt_union,CommonFinite.probeAt_union]
  exact or_congr (C683.WidthTable.other false (p false) (q false) m r e o off)
    (and_congr (C683.WidthTable.other true (p true) (q true) c r e o off) Iff.rfl)

end Yulang.I143.C684.DualChannels
