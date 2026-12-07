import Yulang.I143CheckedFinal688

/-! The lower endpoint of a union with an independent local cannot
always be proved by the legacy all-locals-equal fresh test. The countertest
uses a real observable of an arrow result. Allowing a fixed bottom
override at the independent slot repairs this exact case; no inference or
record decoder is assumed to support that recipe yet. -/
namespace Yulang.I143.C688.SplitSampling
open Common (Ty rowEmpty rowLe Subtype)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (next next_fresh tags)
open C679.NoFiniteProbes (tagged)
open C685.ArrowShape (E O probe_eq)
open C682.NestedEnvelope (Template eval extreme finite brackets)

def f (A : Ty) : Ty := Common.arrow A rowEmpty A rowEmpty
def whole (A B : Ty) : Ty := .union (f A) B
def lower : Ty := Common.arrow .top rowEmpty .bottom rowEmpty
def probeSource : Ty := Common.arrow .top rowEmpty .top rowEmpty

def templ : Template Unit := .fn (.hole ()) rowEmpty (.hole ()) rowEmpty

theorem lower_from_override (Q : T) (d r j : Nat) (fresh : j ∉ tags Q)
    (test : ProducerLeAt rowLe r Q (Common.observeTy d (whole (tagged j) .bottom))) :
    ProducerLeAt rowLe r Q (Common.observeTy d lower) := by
  have direct : ProducerLeAt rowLe r Q (Common.observeTy d (f (tagged j))) := by
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    apply (producerLeAt_iff_probe _ _ _).mp test e o
    exact (CommonFinite.probeAt_union _ _ _ _).mpr ⟨h,CommonFinite.probeAt_bottom _ _⟩
  exact (finite templ d r Q j fresh).1 direct

theorem lower_exact (T : Ty) :
    (∀ A B, Subtype T (whole A B)) ↔ Subtype T lower := by
  constructor
  · intro all d
    let Q := Common.observeTy d T
    let j := next (tags Q)
    apply (producerLe_iff_probe _ _).mpr
    intro r
    have step := lower_from_override Q d r j (next_fresh _) ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp
      (all (tagged j) .bottom d) r))
    exact (producerLeAt_iff_probe _ _ _).mp step
  · intro bound A B
    have base : Subtype lower (f A) := (brackets templ (fun _ => A)).1
    have join := ((Common.common_union_is_join (f A) B (whole A B)).mp (Common.subtype_refl _)).1
    exact Common.subtype_trans bound (Common.subtype_trans base join)

theorem sample_compare (d r j : Nat) :
    ProducerLeAt rowLe r (Common.observeTy d probeSource) (Common.observeTy d (whole (tagged j) (tagged j))) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro en o yes
  rcases (CommonFinite.probeAt_union _ _ _ _).mp yes with ⟨usesArrow,usesTag⟩
  rw [probe_eq] at usesArrow usesTag ⊢
  cases d with
  | zero =>
    cases o <;> first | contradiction | trivial | exact usesArrow
  | succ d =>
    cases o <;> first | contradiction | trivial | exact usesArrow

theorem below_lower_fails : ¬ Subtype probeSource lower := by
  intro wrong
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have ask : ProbeAt rowLe 0 e (Common.observeTy 1 lower) (.arrowResult .impossible) := by
    rw [probe_eq]
    trivial
  have no := (producerLeAt_iff_probe _ _ _).mp (wrong 1 0) e _ ask
  rw [probe_eq] at no
  contradiction

theorem diagonal_lower_rejected :
    let Q := Common.observeTy 1 probeSource
    let j := next (tags Q)
    ProducerLeAt rowLe 0 Q (Common.observeTy 1 (whole (tagged j) (tagged j))) ∧
      ¬ ProducerLeAt rowLe 0 Q (Common.observeTy 1 lower) := by
  dsimp only
  refine ⟨sample_compare _ _ _,?_⟩
  intro wrong
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have ask : ProbeAt rowLe 0 e (Common.observeTy 1 lower) (.arrowResult .impossible) := by
    rw [probe_eq]
    trivial
  have no := (producerLeAt_iff_probe _ _ _).mp wrong e _ ask
  rw [probe_eq] at no
  contradiction

end Yulang.I143.C688.SplitSampling
