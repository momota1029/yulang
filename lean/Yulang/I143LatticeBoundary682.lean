import Yulang.I143NestedEnvelope682

/-! A fresh label is not a sufficient target test through arbitrary
unions, even if all candidate labels are tested. -/
namespace Yulang.I143.C682.LatticeBoundary

open Common (Ty Subtype Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T)
open C679.NoFiniteProbes (tagged)

def boolPair : Ty := Common.pair (.base .bool) (.base .bool)
def weakPair : Ty := Common.pair .top .top
def family (a : Ty) : Ty := .union a boolPair

theorem finite_role (r label : Nat) (payload left right first last : T) :
    ProducerLeAt rowLe r (.pair first last) (.union (.variant label payload) (.pair left right)) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  cases r <;> cases o <;> first | exact True.intro | exact seen.2 | exact False.elim seen.1

theorem every_tag (label : Nat) : Subtype weakPair (family (tagged label)) := by
  intro d
  cases d with
  | zero =>
    change ∀ r, ProducerLeAt rowLe r (.pair .bottom .bottom)
      (.union (.variant label .bottom) (.pair .bottom .bottom))
    intro r
    exact finite_role r label _ _ _ _ _
  | succ d =>
    change ∀ r, ProducerLeAt rowLe r (.pair .top .top)
      (.union (.variant label (.base .bool)) (.pair (.base .bool) (.base .bool)))
    intro r
    exact finite_role r label _ _ _ _ _

theorem bottom_fails : ¬ Subtype weakPair (family .bottom) := by
  intro h
  let e : CommonFinite.Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have out := (producerLe_iff_probe _ _).mp (h 1) 0 e (.pairFirst (.base .bool))
    (⟨True.intro,rfl⟩ : ProbeAt rowLe 0 e
      (.union .bottom (.pair (.base .bool) (.base .bool))) (.pairFirst (.base .bool)))
  exact out

theorem literal_tag_tests_not_exact :
    (∀ j, Subtype weakPair (family (tagged j))) ∧ ¬ ∀ a, Subtype weakPair (family a) :=
  ⟨every_tag,fun all => bottom_fails (all .bottom)⟩

theorem this_lower_exists (L : Ty) :
    (∀ a, Subtype L (family a)) ↔ Subtype L (family .bottom) := by
  constructor
  · exact fun h => h .bottom
  · intro h a
    exact Common.subtype_trans h (Common.common_union_mono
      (CommonEffectTypeNormalisation.bottom_subtype a) (Common.subtype_refl _))

end Yulang.I143.C682.LatticeBoundary
