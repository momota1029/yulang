import Yulang.I143ClauseBudget687

/-! Structural templates whose varying local occupies only whole
arrow domains. Static captured types need not be simple or finite. -/
namespace Yulang.I143.C687.NegativeTemplate
open Common (Ty Row rowLe Subtype)
open C681.Rectangles (T)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C685.ArrowShape (E O atStep probe_eq)

inductive Domain where
  | slot
  | fixed (ty : Ty)

def Domain.fill (A : Ty) : Domain → Ty
  | .slot => A
  | .fixed B => B

inductive Shape where
  | fixed (t : Ty)
  | union (a b : Shape)
  | inter (a b : Shape)
  | pair (a b : Shape)
  | variant (label : Nat) (a : Shape)
  | record (label : Nat) (a b : Shape)
  | arrow (dom : Domain) (ri ro : Row) (res : Shape)

def fill (A : Ty) : Shape → Ty
  | .fixed t => t
  | .union a b => .union (fill A a) (fill A b)
  | .inter a b => .inter (fill A a) (fill A b)
  | .pair a b => Common.pair (fill A a) (fill A b)
  | .variant l a => .variant l (.node (fill A a))
  | .record l a b => Common.record l (fill A a) (fill A b)
  | .arrow dom ri ro res => Common.arrow (dom.fill A) ri (fill A res) ro

def slotView (A : Ty) : Nat → T
  | 0 => .bottom
  | d+1 => Common.observeTy d A

def view (A : Ty) (d : Nat) : Shape → T
  | .fixed t => Common.observeTy d t
  | .union a b => .union (view A d a) (view A d b)
  | .inter a b => .inter (view A d a) (view A d b)
  | .pair a b => match d with
    | 0 => .pair .bottom .bottom
    | d+1 => .pair (view A d a) (view A d b)
  | .variant l a => .variant l (match d with | 0 => .bottom | d+1 => view A d a)
  | .record l a b => .record l (match d with | 0 => .bottom | d+1 => view A d a) (view A d b)
  | .arrow dom ri ro res => .arrow (slotView (dom.fill A) d) ri
      (match d with | 0 => .bottom | d+1 => view A d res) ro

theorem view_exact (A : Ty) (d : Nat) (s : Shape) : Common.observeTy d (fill A s) = view A d s := by
  induction s generalizing d with
  | fixed _ => rfl
  | union a b ia ib =>
    change CommonFinite.Ty.union (Common.observeTy d (fill A a)) (Common.observeTy d (fill A b)) = _
    rw [ia,ib]; rfl
  | inter a b ia ib =>
    change CommonFinite.Ty.inter (Common.observeTy d (fill A a)) (Common.observeTy d (fill A b)) = _
    rw [ia,ib]; rfl
  | pair a b ia ib =>
    cases d with
    | zero => rfl
    | succ d =>
      change CommonFinite.Ty.pair (Common.observeTy d (fill A a)) (Common.observeTy d (fill A b)) = _
      rw [ia,ib]; rfl
  | variant l a ih =>
    cases d with
    | zero => rfl
    | succ d =>
      change CommonFinite.Ty.variant l (Common.observeTy d (fill A a)) = _
      rw [ih]; rfl
  | record l a b ia ib =>
    cases d with
    | zero =>
      change CommonFinite.Ty.record l .bottom (Common.observeTy 0 (fill A b)) = _
      rw [ib]; rfl
    | succ d =>
      change CommonFinite.Ty.record l (Common.observeTy d (fill A a)) (Common.observeTy (d+1) (fill A b)) = _
      rw [ia,ib]; rfl
  | arrow dom i o res ih =>
    cases d with
    | zero => rfl
    | succ d =>
      change CommonFinite.Ty.arrow (Common.observeTy d (dom.fill A)) i (Common.observeTy d (fill A res)) o = _
      rw [ih]; rfl

theorem antitone (s : Shape) (A B : Ty) (before : Subtype B A) :
    Subtype (fill A s) (fill B s) := by
  induction s with
  | fixed t => exact Common.subtype_refl _
  | union a b ia ib => exact Common.common_union_mono ia ib
  | inter a b ia ib => exact Common.common_inter_mono ia ib
  | pair a b ia ib => exact (Common.common_pair_iff _ _ _ _).mpr ⟨ia,ib⟩
  | variant l a ih => exact (Common.common_variant_iff l _ _).mpr ih
  | record l a b ia ib => exact Common.common_record_mono l ia ib
  | arrow dom i o res ih =>
    have arg : Subtype (dom.fill B) (dom.fill A) := by
      cases dom
      · exact before
      · exact Common.subtype_refl _
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨arg,Common.rowLe_refl _,ih,Common.rowLe_refl _⟩

def terminal : O → Option Nat
  | .arrowArgument k => some k
  | .pairFirst o | .pairLast o | .field _ o | .optional _ o | .variant _ o | .arrowResult o => terminal o
  | _ => none

def same (A B : Ty) (e : E) (r : Nat) (o : O) : Prop :=
  ∀ k, terminal o = some k → ∀ d, atStep r (e.types k) (slotView A d) ↔
    atStep r (e.types k) (slotView B d)

theorem slot_read (s : Shape) (A B : Ty) (e : E) (r d : Nat) (m : List Nat) (o : O)
    (equal : same A B e r o) :
    MaskedProbeStep rowLe e (atStep r) m (view A d s) o ↔
      MaskedProbeStep rowLe e (atStep r) m (view B d s) o := by
  induction s generalizing d m o with
  | fixed _ => rfl
  | union a b ia ib =>
    cases o <;> simp only [view,MaskedProbeStep] <;>
      first | rfl | exact and_congr (ia d m _ equal) (ib d m _ equal)
  | inter a b ia ib =>
    cases o <;> simp only [view,MaskedProbeStep] <;>
      first | rfl | exact or_congr (ia d m _ equal) (ib d m _ equal)
  | pair a b ia ib =>
    cases d
    · rfl
    · cases o <;> simp only [view,MaskedProbeStep] <;>
        first | rfl | exact ia _ [] _ equal | exact ib _ [] _ equal
  | variant l a ih =>
    cases d
    · rfl
    · cases o <;> simp only [view,MaskedProbeStep] <;>
        first | rfl | exact and_congr Iff.rfl (ih _ [] _ equal)
  | record l a b ia ib =>
    cases o with
    | field k q =>
      by_cases flag : k = l ∧ l ∉ m
      · cases d with
        | zero => simp [view,MaskedProbeStep,flag]
        | succ n => simpa only [view,MaskedProbeStep,ite_eq_left flag] using ia n [] q equal
      · cases d <;> simp only [view,MaskedProbeStep,ite_eq_right flag] <;> exact ib _ m _ equal
    | optional k q =>
      by_cases flag : k = l ∧ l ∉ m
      · cases d with
        | zero => simp [view,MaskedProbeStep,flag]
        | succ n => simpa only [view,MaskedProbeStep,ite_eq_left flag] using ia n [] q equal
      · cases d <;> simp only [view,MaskedProbeStep,ite_eq_right flag] <;>
          exact or_congr (ib _ m _ equal) Iff.rfl
    | _ => all_goals rfl
  | arrow dom i o res ih =>
    cases o with
    | arrowArgument k =>
      cases dom
      · exact equal k rfl d
      · rfl
    | arrowResult x =>
      cases d
      · rfl
      · exact ih _ [] _ equal
    | _ => all_goals rfl

end Yulang.I143.C687.NegativeTemplate
