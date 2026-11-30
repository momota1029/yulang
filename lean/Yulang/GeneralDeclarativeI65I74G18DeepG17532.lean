import Yulang.GeneralDeclarativeI65I74G18DeepControls532
import Yulang.GeneralDeclarativeI65I74G18ToG17532
import Yulang.GeneralDeclarativeI65I74G17SourcePath531

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
open ExactUnfinished531

def input532 : PhysicalSite531 := inputSite531 consumer ⟨0,by decide⟩
def output532 : PhysicalSite531 := outputSite531 leafReq l0

def liveArc532 (a b : PhysicalSite531) : Prop := a = input532 ∧ b = output532

def tape532 (active : Bool) : SupportWire531 :=
  ⟨[⟨input532,.structural⟩,⟨output532,if active then .completed else .structural⟩],[(0,1)]⟩

private theorem tape_cell_is_exact532 (active : Bool) {i : Nat} {c : Cell531}
    (h : (tape532 active).cells[i]? = some c) :
    (i = 0 ∧ c = ⟨input532,.structural⟩) ∨
      (i = 1 ∧ c = ⟨output532,if active then .completed else .structural⟩) := by
  have small : i < 2 := (List.getElem?_eq_some_iff.mp h).1
  have either : i = 0 ∨ i = 1 := by omega
  rcases either with rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  · exact .inr ⟨rfl,(Option.some.inj h).symm⟩

private theorem site_ne532 : input532 ≠ output532 := by decide +kernel

noncomputable def grantedDeepReceipt532 :
    CompletedHeadReceipt531 rules (completedPost532 pre producer)
      (grantedNativeSource532 actualLeaf (true = true)) output532 := by
  let p := canonicalOriginalPort532 port
  let a : ExactPortCatalogue532 p 7 (true = true) := ⟨[p.record 7],by simp⟩
  exact readGrantAsCompletedHead532 port 7 a (p.record 7) (by decide +kernel)

def exactDeepScope532 (active : Bool) :
    OriginalSupportScope531 rules (completedPost532 pre producer) consumer
      (grantedNativeSource532 actualLeaf (active = true)) liveArc532 where
  w := tape532 active
  root := 0
  argument := ⟨0,by decide⟩
  address := ⟨⟨input532,.structural⟩,rfl,rfl⟩
  authored := by
    intro i c h
    have noOrigin : ¬ Nonempty (AuthoredHeadReceipt531 s c.site) := by
      rintro ⟨proof⟩
      have missing := proof.origAt
      change ([] : List GeneralDeclarativeI65.Origin)[c.site.ordinal]? = some proof.source at missing
      simp at missing
    change c.mark = .authored ↔ Nonempty (AuthoredHeadReceipt531 s c.site)
    rw [iff_false_intro noOrigin]
    rcases tape_cell_is_exact532 active h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · decide
    · cases active <;> decide
  completed := by
    intro i c h
    rcases tape_cell_is_exact532 active h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have no := even_with_permission_a_completed_G17_receipt_cannot_move_to_a_different_source_site532
        (pre := pre) (root := producer) (out := actualLeaf) (s := input532)
        (authorized := active = true) site_ne532
      rw [iff_false_intro no]
      decide
    · cases active
      · have no := without_the_independent_grant_even_a_completed_exact_retained_output_is_not_a_G17_receipt532
          (pre := pre) (root := producer) (out := actualLeaf) (s := output532) (by decide : ¬ false = true)
        rw [iff_false_intro no]
        decide
      · exact ⟨fun _ => ⟨grantedDeepReceipt532⟩,fun _ => rfl⟩
  incomplete := by
    intro i c hit mark
    rcases tape_cell_is_exact532 active hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · cases mark
    · cases active <;> cases mark
  arcs := by
    intro i j c d hc hd
    change (i,j) ∈ [(0,1)] ↔ liveArc532 c.site d.site
    rcases tape_cell_is_exact532 active hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases tape_cell_is_exact532 active hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals simp [liveArc532,site_ne532,(Ne.symm site_ne532)]

theorem one_real_two_level_released_source_is_seen_by_the_existing_G17_scope532 :
    rawPending531 s consumer (exactDeepScope532 true).w.table 0 = .reopenHead ∧
    rawPending531 s consumer (exactDeepScope532 false).w.table 0 ≠ .reopenHead := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
