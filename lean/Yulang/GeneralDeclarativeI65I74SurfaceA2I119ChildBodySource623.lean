import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyReject623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Roster623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

macro "altered_all" : tactic =>
  `(tactic| (
    intro j
    rcases j with ⟨v,hv⟩
    change v < 16 at hv
    have hi : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
        v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 := by omega
    rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;>
      subst v <;> simp [exFile,leftRole,rightRole,pairRole,finalRole,makeCall,finishCall,exReference,exClaim,Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.exClaim]))

theorem exLeftRoleAt : UniqueRoleAt exFile "LeftLabel" leftRole :=
  ⟨rfl,⟨4,by decide⟩,rfl,by altered_all⟩
theorem exRightRoleAt : UniqueRoleAt exFile "RightLabel" rightRole :=
  ⟨rfl,⟨5,by decide⟩,rfl,by altered_all⟩
theorem exPairRoleAt : UniqueRoleAt exFile "PairLabel" pairRole :=
  ⟨rfl,⟨6,by decide⟩,rfl,by altered_all⟩
theorem exFinalRoleAt : UniqueRoleAt exFile "FinalLabel" finalRole :=
  ⟨rfl,⟨7,by decide⟩,rfl,by altered_all⟩

private theorem exRootWins : Wins exFile (.root "make_ready") 11 :=
  (selected_roster_matches_source623 exFile (.root "make_ready") 11).mp rootWinner

private theorem exLeftWins : Wins exFile (.child "LeftLabel" "seed") 9 :=
  (selected_roster_matches_source623 exFile (.child "LeftLabel" "seed") 9).mp leftWinner

private theorem exRightWins : Wins exFile (.child "RightLabel" "seed") 10 :=
  (selected_roster_matches_source623 exFile (.child "RightLabel" "seed") 10).mp rightWinner

private theorem exNextWins : Wins exFile (.next "finish" "rose") 13 :=
  (selected_roster_matches_source623 exFile (.next "finish" "rose") 13).mp nextWinner

set_option maxRecDepth 8192 in
theorem exAuthoredCompletedRelease :
    AuthoredCompletedRelease622 exFile 15 exClaim exReference := by
  unfold AuthoredCompletedRelease622
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by (unfold OnlyBinding; altered_all),
    ⟨rfl,by altered_all⟩,exRootWins,exLeftWins,exRightWins,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    exPairRoleAt,rfl,rfl,rfl,
    exLeftRoleAt,exRightRoleAt,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,by altered_all⟩,⟨rfl,by altered_all⟩,?_,⟨rfl,by altered_all⟩,rfl⟩
  refine ⟨fun v => if v = "x" then some "rose" else none, ?_, rfl, ?_, ?_⟩
  · change (if "x" = "x" then some "rose" else none) = some "rose"
    simp
  · change (if "x" = "x" then some "rose" else none) = some "rose"
    simp
  · intro v h
    have hv : v = "x" := by
      by_cases hv' : v = "x"
      · exact hv'
      · simp [hv'] at h
    subst v
    exact Or.inl rfl

set_option maxRecDepth 8192 in
theorem exOriginalAfterRead : OriginalAfterRead622 exFile exClaim exReference := by
  exact ⟨exNextWins,rfl,exFinalRoleAt,rfl,rfl,rfl,rfl,rfl,rfl⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
