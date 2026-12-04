import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Replay620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span receiverType itemType)

theorem reservation_sites_have_pairwise_distinct_slots {n owner : Nat} (ho : owner < n) :
    ([address n owner .first,address n owner .second,address n owner .parent] : List Nat).Nodup := by
  have distinct {s t : SiteIndex} (hne : s ≠ t) : address n owner s ≠ address n owner t :=
    fun he => hne (reservation_is_injective ho ho he).2
  simp [distinct (s := .first) (t := .second) (by decide),
    distinct (s := .first) (t := .parent) (by decide),
    distinct (s := .second) (t := .parent) (by decide)]

theorem assigned_ground_state_really_fits_the_three_physical_writes
    {n q owner e : Nat} (hq : q < n) (ho : owner < n)
    (sl sr so : Span) (vl vr vo : Nat) :
    let ws := [whereWrite n owner false sl vl,whereWrite n owner true sr vr,rootWrite n owner so vo]
    Fits q e ws (stateAfter q e ws) := by
  intro ws
  have early {s : SiteIndex} :
      address n owner s ≠ receiverType q ∧ address n owner s ≠ itemType q :=
    ground_input_slots_are_separate (i := owner) hq s
  have distinct {s t : SiteIndex} (hne : s ≠ t) : address n owner s ≠ address n owner t :=
    fun he => hne (reservation_is_injective ho ho he).2
  have rl : receiverType q ≠ itemType q := by simp [receiverType,itemType]
  have pair : ∀ s : SiteIndex, address n owner s ≠ receiverType q ∧ address n owner s ≠ itemType q := fun _ => early
  have xl := pair .first
  have xr := pair .second
  have xo := pair .parent
  have lr := distinct (s := .second) (t := .first) (by decide)
  have lo := distinct (s := .parent) (t := .first) (by decide)
  have ro := distinct (s := .parent) (t := .second) (by decide)
  simp [Fits,ws,stateAfter,lookup,whereWrite,rootWrite,rl,
    Ne.symm xl.1,Ne.symm xl.2,Ne.symm xr.1,Ne.symm xr.2,Ne.symm xo.1,Ne.symm xo.2,Ne.symm lr,Ne.symm lo,Ne.symm ro]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
