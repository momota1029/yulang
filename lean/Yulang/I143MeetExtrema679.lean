import Yulang.I143ArrowJoin679

/-! A pair of correlated extreme assignments can have a greatest lower
bound even when no single assignment attains it. Arrow inputs and results
are distinct observations; these proofs preserve fixed rows exactly. -/
namespace Yulang.I143.C679.MeetExtrema
open Common (Ty Subtype Equivalent arrow pair)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)
open CommonEffectTypeNormalisation (inter_upper_iff)

theorem pair_group (a b c d : Ty) :
    Equivalent (.inter (pair a b) (pair c d)) (pair (.inter a c) (.inter b d)) := by
  apply (CommonCanonicalShapes.equivalent_iff_probes _ _).mpr
  intro depth rank env obs
  cases depth <;> cases rank <;> cases obs <;>
    simp [Common.pair,Common.observeTy,CommonSyntax.Layer.evalAt,
      CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep]

/-- A precise dual law, not an arbitrary arrow-meet identity. At these
endpoints one arrow provides every argument probe and the other supplies
every result probe; both have the same input and output rows. -/
theorem inner_extrema_meet (ri ro : Common.Row) :
    Equivalent (.inter (arrow .top ri .top ro) (arrow .bottom ri .bottom ro))
      (arrow .top ri .bottom ro) := by
  apply (CommonCanonicalShapes.equivalent_iff_probes _ _).mpr
  intro depth rank env obs
  cases depth <;> cases rank <;> cases obs <;>
    simp [Common.arrow,Common.observeTy,CommonSyntax.Layer.evalAt,
      CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep]
  case succ.zero.arrowResult =>
    rename_i obs
    cases obs <;> simp [MaskedProbeStep]
  case succ.succ.arrowArgument =>
    rename_i depth rank name
    intro _ next obs known
    cases rank <;> cases obs <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]
  case succ.succ.arrowResult =>
    rename_i obs
    cases obs <;> simp [MaskedProbeStep]


theorem inter_refl (x : Ty) : Equivalent (.inter x x) x :=
  ⟨((inter_upper_iff _ _ _).mp (Common.subtype_refl (.inter x x))).1,
    (inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩⟩

theorem top_bottom : Equivalent (.inter .top .bottom) .bottom :=
  ⟨((inter_upper_iff _ _ _).mp (Common.subtype_refl (.inter .top .bottom))).2,
    (inter_upper_iff _ _ _).mpr
      ⟨CommonEffectTypeNormalisation.bottom_subtype _, Common.subtype_refl _⟩⟩

end Yulang.I143.C679.MeetExtrema
