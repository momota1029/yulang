import Yulang.I144ArrowPilotC694

/-! The union factorization may not be turned around by a formal duality.
A demand may accept the union of two arrow domains without accepting either
domain as an individual argument bound. -/
namespace Yulang.I144.C694.ArrowCover.MeetBoundary
open CommonFinite

def baseB : Common.Ty := .base .bool
def baseI : Common.Ty := .base .int
def result : Common.Ty := .base .unit

def narrowA := Common.arrow baseB Common.rowEmpty result Common.rowEmpty
def narrowB := Common.arrow baseI Common.rowEmpty result Common.rowEmpty
def combined := Common.arrow (.union baseB baseI) Common.rowEmpty result Common.rowEmpty

def finiteB : CommonFinite.Ty Common.Row := .base .bool
def finiteI : CommonFinite.Ty Common.Row := .base .int
def finiteDomain : CommonFinite.Ty Common.Row := .union finiteB finiteI
def demandEnv : Environment Common.Row := ⟨fun _ => finiteDomain,fun _ => []⟩

theorem below_meet : Common.Subtype combined (.inter narrowA narrowB) := by
  apply (Common.common_inter_is_meet _ _ _).mpr
  exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨fun _ => producerLe_union_left _ _,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩,
   (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨fun _ => producerLe_union_right _ _,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩⟩

theorem meet_not_below_combined :
    ¬ Common.Subtype (.inter narrowA narrowB) combined := by
  intro bad
  let targetObs : Observation Common.Row := .arrowArgument 0
  have yes : ProbeAt Common.rowLe 2 demandEnv (Common.observeTy 1 combined) targetObs := by
    change ∀ env obs, ProbeAt Common.rowLe 1 env finiteDomain obs →
      ProbeAt Common.rowLe 1 env finiteDomain obs
    intro _ _ h
    exact h
  have found := (producerLe_iff_probe _ _).mp (bad 1) 2 demandEnv targetObs yes
  change ((∀ env obs, ProbeAt Common.rowLe 1 env finiteB obs →
        ProbeAt Common.rowLe 1 env finiteDomain obs) ∨
      ∀ env obs, ProbeAt Common.rowLe 1 env finiteI obs →
        ProbeAt Common.rowLe 1 env finiteDomain obs) at found
  rcases found with fromB | fromI
  · have no := fromB demandEnv (.base .bool) (by simp [ProbeAt,ProbeStep,MaskedProbeStep,finiteB])
    simp [ProbeAt,ProbeStep,MaskedProbeStep,finiteDomain,finiteB,finiteI] at no
  · have no := fromI demandEnv (.base .int) (by simp [ProbeAt,ProbeStep,MaskedProbeStep,finiteI])
    simp [ProbeAt,ProbeStep,MaskedProbeStep,finiteDomain,finiteB,finiteI] at no

end Yulang.I144.C694.ArrowCover.MeetBoundary
