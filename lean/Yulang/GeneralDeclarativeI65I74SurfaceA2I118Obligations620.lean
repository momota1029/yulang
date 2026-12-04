import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Model620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118

/-- The remaining first general ingress bridge: every canonical file
must be read, not only the finite control corpus. Independent source
syntax does not include decode success. -/
def CanonicalFileDecoderCompleteI118 : Prop :=
  ∀ b f, Canonical b f → decode b = some f

def RecomputedPhysicalSoundI118 : Prop :=
  ∀ b f q rpt w, Canonical b f → evaluateFile f q = some (rpt,w) →
    ∃ c e item tag s, GroundOnly f ∧ ActualGroundCall f q c e ∧ c.operand = .variant item tag ∧
      ExactPhysical f q e c item s rpt w

def RecomputedPhysicalCompleteI118 : Prop :=
  ∀ b f q c e item tag s, Canonical b f → GroundOnly f → ActualGroundCall f q c e →
    c.operand = .variant item tag → PositiveAt f c item s →
    ∃ rpt w, ExactPhysical f q e c item s rpt w ∧ evaluateFile f q = some (rpt,w)

/-- This composes named obligations without changing the frozen
statement, and does not assert any of the open bridges. -/
theorem close_fixed_target_from_decoder_and_election_bridges
    (roundtrip : CanonicalFileDecoderCompleteI118)
    (sound : RecomputedPhysicalSoundI118) (complete : RecomputedPhysicalCompleteI118) :
    ScopedCanonicalTwoWhereI118 := by
  constructor
  · intro b q rpt w checked
    have eval : evaluate b q = some (rpt,w) := of_decide_eq_true checked
    cases dec : decode b with
    | none => simp [evaluate,dec] at eval
    | some f =>
      have c := decoded_is_canonical dec
      obtain ⟨call,e,item,tag,s,ground,loc,operand,evidence⟩ :=
        sound b f q rpt w c (by simpa [evaluate,dec] using eval)
      exact ⟨f,call,e,item,tag,s,c,ground,loc,operand,evidence⟩
  · intro b f q c e item tag s canon ground loc operand pos
    obtain ⟨rpt,w,h,run⟩ := complete b f q c e item tag s canon ground loc operand pos
    refine ⟨rpt,w,h,?_⟩
    simp [checkOriginal,evaluate,roundtrip b f canon,run]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
