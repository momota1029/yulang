import Yulang.I143CertifiedCellResume687

/-! Follow one observation through a repeated-domain arrow spine.
A live argument has an actual name and observation depth. -/
namespace Yulang.I143.C687.RepeatedSpine
open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E O atStep probe_eq)
open C681.AdaptiveTags (tags next next_fresh)
open FreshVariantBound (missing_fresh)

abbrev Frame := Row × Row

def chain (A B : Ty) : List Frame → Ty
  | [] => B
  | (ri,ro) :: rest => Common.arrow A ri (chain A B rest) ro

def family (A B : Ty) (F : List Frame) : Ty := .inter A (chain A B F)

def site : List Frame → Nat → O → Option (Nat × Nat)
  | _ :: _, d+1, .arrowArgument k => some (k,d)
  | _ :: rest, d+1, .arrowResult p => site rest d p
  | _, _, _ => none

theorem observe_chain (A B : Ty) (f : Frame) (fs : List Frame) (d : Nat) :
    Common.observeTy (d+1) (chain A B (f::fs)) =
      .arrow (Common.observeTy d A) f.1 (Common.observeTy d (chain A B fs)) f.2 := rfl

theorem bottom_chain_order (A A' B B' : Ty) (F : List Frame)
    (arg : Subtype A' A) (res : Subtype B B') : Subtype (chain A B F) (chain A' B' F) := by
  induction F with
  | nil => exact res
  | cons f fs ih =>
    exact (Common.common_arrow_iff A A' _ _ f.1 f.1 f.2 f.2).mpr
      ⟨arg,Common.rowLe_refl _,ih,Common.rowLe_refl _⟩

theorem at_site (A B : Ty) (F : List Frame) (d r : Nat) (e : E) (o : O)
    (k d' : Nat) (h : site F d o = some (k,d')) :
    ProbeAt rowLe r e (Common.observeTy d (chain A B F)) o ↔
      atStep r (e.types k) (Common.observeTy d' A) := by
  induction F generalizing d o with
  | nil => cases d <;> cases o <;> contradiction
  | cons f fs ih =>
    cases d with
    | zero => cases o <;> contradiction
    | succ d =>
      cases o with
      | arrowArgument j =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [observe_chain,probe_eq]
        rfl
      | arrowResult o =>
        rw [observe_chain,probe_eq]
        have q := ih d o h
        rw [probe_eq] at q
        exact q
      | _ => all_goals contradiction

theorem away_site (B : Ty) (F : List Frame) (d r : Nat) (e : E) (o : O)
    (h : site F d o = none) :
    ProbeAt rowLe r e (Common.observeTy d (chain .top B F)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (chain .bottom B F)) o := by
  induction F generalizing d o with
  | nil => exact Iff.rfl
  | cons f fs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [observe_chain,observe_chain]
      cases o with
      | arrowArgument _ => contradiction
      | arrowResult o =>
        have a := ih d o h
        rw [probe_eq,probe_eq]
        rw [probe_eq,probe_eq] at a
        exact a
      | _ => all_goals cases r <;> rfl

theorem known_site_is_arrow (F : List Frame) (d : Nat) (o : O) (k d' : Nat)
    (h : site F d o = some (k,d')) :
    (∃ j, o = .arrowArgument j) ∨ ∃ p, o = .arrowResult p := by
  cases F <;> cases d <;> cases o <;> try contradiction
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem variant_cannot_supply (F : List Frame) (d r : Nat) (e : E) (o : O) (k d' l : Nat)
    (h : site F d o = some (k,d')) :
    ¬ ProbeAt rowLe r e (Common.observeTy d (.variant l (.node .top) : Ty)) o := by
  rcases known_site_is_arrow F d o k d' h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    (rw [probe_eq]; cases d <;> exact id)

theorem selected_fresh (D : T) (e : E) (d r l : Nat) (f : l ∉ tags D)
    (want : atStep r D (Common.observeTy d (.variant l (.node .top) : Ty))) :
    atStep r D .bottom := by
  cases r with
  | zero => trivial
  | succ r =>
    have ok : ProducerLeAt rowLe r D .bottom := by
      apply Classical.byContradiction
      intro no
      have vis : ProbeAt rowLe r e (Common.observeTy d (.variant l (.node .top) : Ty)) (.variant l .trivial) := by
        cases d <;> cases r <;> exact ⟨rfl,trivial⟩
      exact missing_fresh D e r l no f (want e _ vis)
    exact (producerLeAt_iff_probe _ _ _).mp ok

/-- All arguments in the tested atom are unchanged and shared.
This theorem needs no positive-orientation premise on the result:
it is used only by the reverse inequality and the displayed bound. -/
theorem transfer (Result : Ty → Ty) (F : List Frame) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (family A (Result A) F)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (chain .bottom (Result .top) F)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  cases occurs : site F d o with
  | none =>
    have t := (producerLeAt_iff_probe _ _ _).mp (all .top) e o seen
    change ProbeAt rowLe r e (.inter (Common.observeTy d (.top : Ty))
      (Common.observeTy d (chain .top (Result .top) F))) o at t
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp t with top | arrows
    · rw [probe_eq] at top
      cases d <;> cases o <;> first | contradiction | exact CommonFinite.probeAt_trivial _ _
    · exact (away_site _ _ _ _ _ _ occurs).mp arrows
  | some kd =>
    let D := e.types kd.1
    let tag := next (tags D)
    let A : Ty := .variant tag (.node .top)
    have t := (producerLeAt_iff_probe _ _ _).mp (all A) e o seen
    change ProbeAt rowLe r e (.inter (Common.observeTy d A) (Common.observeTy d (chain A (Result A) F))) o at t
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp t with direct | chainTest
    · exact False.elim (variant_cannot_supply F d r e o kd.1 kd.2 tag occurs direct)
    · apply (at_site .bottom (Result .top) F d r e o kd.1 kd.2 occurs).mpr
      have a := (at_site A (Result A) F d r e o kd.1 kd.2 occurs).mp chainTest
      have b := selected_fresh D e kd.2 r tag (next_fresh (tags D)) a
      change atStep r D .bottom
      exact b

theorem exact_high (Result : Ty → Ty) (F : List Frame) (d r : Nat) (Q : T)
    (ordered : ∀ A, Subtype (Result A) (Result .top)) :
    (∀ A, ProducerLeAt rowLe r (Common.observeTy d (family A (Result A) F)) Q) ↔
      ProducerLeAt rowLe r (Common.observeTy d (chain .bottom (Result .top) F)) Q := by
  refine ⟨transfer Result F d r Q, ?_⟩
  intro cmp A
  have projection := ((Common.common_inter_is_meet A (chain A (Result A) F) (family A (Result A) F)).mp
    (Common.subtype_refl _)).2
  have chain := bottom_chain_order A .bottom (Result A) (Result .top) F
    (CommonEffectTypeNormalisation.bottom_subtype _) (ordered A)
  exact (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ((Common.subtype_trans projection chain) d r) e o
      ((producerLeAt_iff_probe _ _ _).mp cmp e o h))

end Yulang.I143.C687.RepeatedSpine
