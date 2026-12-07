import Yulang.I143C686Preservation

/-! The unsupported split-table cell has a real variance conflict,
not just an endpoint parser heuristic.  Its first argument admits
neither a general covariant nor a general contravariant comparison. -/
namespace Yulang.I143.C686.MixedCellVariance
open Common (Ty rowEmpty rowLe Subtype)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E probe_eq)

def cell (A B : Ty) : Ty := .inter A (Common.arrow A rowEmpty B rowEmpty)
def unit : Ty := .base .unit
def bool : Ty := .base .bool

theorem covariant_fail : ¬ Subtype (cell bool unit) (cell .top unit) := by
  intro below
  let E0 : E := ⟨fun _ => .top,fun _ => []⟩
  have yes : ProbeAt rowLe 1 E0 (Common.observeTy 1 (cell .top unit)) (.arrowArgument 0) := by
    change ProbeAt rowLe 1 E0 (.inter .top (.arrow .top rowEmpty (.base .unit) rowEmpty) : T) (.arrowArgument 0)
    exact Or.inr (fun _ _ h => h)
  have no := (producerLeAt_iff_probe _ _ _).mp (below 1 1) E0 _ yes
  change ProbeAt rowLe 1 E0
    (.inter (.base .bool) (.arrow (.base .bool) rowEmpty (.base .unit) rowEmpty) : T) (.arrowArgument 0) at no
  rcases (CommonFinite.probeAt_inter _ _ _ _).mp no with bt | ar
  · contradiction
  · change ∀ e o, ProbeAt rowLe 0 e (.base .bool : T) o → ProbeAt rowLe 0 e .top o at ar
    exact ar E0 (.base .bool) rfl

theorem contravariant_fail : ¬ Subtype (cell .top unit) (cell .bottom unit) := by
  intro below
  let E0 : E := ⟨fun _ => .top,fun _ => []⟩
  have yes : ProbeAt rowLe 0 E0 (Common.observeTy 1 (cell .bottom unit)) .impossible := by
    change ProbeAt rowLe 0 E0 (.inter .bottom (.arrow .bottom rowEmpty (.base .unit) rowEmpty) : T) .impossible
    exact Or.inl trivial
  have no := (producerLeAt_iff_probe _ _ _).mp (below 1 0) E0 .impossible yes
  change False ∨ False at no
  exact no.elim id id

theorem no_sign :
    (¬ ∀ A B, Subtype A B → Subtype (cell A unit) (cell B unit)) ∧
    (¬ ∀ A B, Subtype A B → Subtype (cell B unit) (cell A unit)) :=
  ⟨fun h => covariant_fail (h bool .top (CommonEffectTypeNormalisation.subtype_top _)),
    fun h => contravariant_fail (h .bottom .top (CommonEffectTypeNormalisation.bottom_subtype _))⟩

end Yulang.I143.C686.MixedCellVariance
