import FixtureBytes

open C656Fixture C656FixtureBytes
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C656Slices

set_option maxRecDepth 9000
set_option cbv.maxSteps 12000000
set_option maxHeartbeats 90000000

theorem raw_size : raw.size = 527 := by cbv

theorem raw_slice (r lo hi : Nat) (t : String) (lt : lo < hi) (limit : hi ≤ 527)
    (cut : raw.extract lo hi = t.toUTF8) :
    sliceWritten fixture ⟨"a.yu",r,lo,hi⟩ t := by
  unfold sliceWritten
  rw [actualBytes]
  exact ⟨rfl,lt,raw_size.symm ▸ limit,cut⟩

theorem cut_wholeCall : sliceWritten fixture ⟨"a.yu",13,497,526⟩ "my b = ({v: \\z -> \"k\"}).v (x)" := by
  exact raw_slice 13 497 526 "my b = ({v: \\z -> \"k\"}).v (x)" (by decide) (by decide) (by cbv)

theorem cut_receiver : sliceWritten fixture ⟨"a.yu",13,505,519⟩ "{v: \\z -> \"k\"}" := by
  exact raw_slice 13 505 519 "{v: \\z -> \"k\"}" (by decide) (by decide) (by cbv)

theorem cut_method : sliceWritten fixture ⟨"a.yu",13,521,522⟩ "v" := by
  exact raw_slice 13 521 522 "v" (by decide) (by decide) (by cbv)

theorem cut_argument : sliceWritten fixture ⟨"a.yu",13,524,525⟩ "x" := by
  exact raw_slice 13 524 525 "x" (by decide) (by decide) (by cbv)

theorem cut_memberName : sliceWritten fixture ⟨"a.yu",13,506,507⟩ "v" := by
  exact raw_slice 13 506 507 "v" (by decide) (by decide) (by cbv)

theorem cut_memberBody : sliceWritten fixture ⟨"a.yu",13,515,518⟩ "\"k\"" := by
  exact raw_slice 13 515 518 "\"k\"" (by decide) (by decide) (by cbv)

theorem cut_declBinder : sliceWritten fixture ⟨"a.yu",7,361,363⟩ "'r" := by
  exact raw_slice 7 361 363 "'r" (by decide) (by decide) (by cbv)

theorem cut_fieldBinder : sliceWritten fixture ⟨"a.yu",7,376,378⟩ "'r" := by
  exact raw_slice 7 376 378 "'r" (by decide) (by decide) (by cbv)

theorem cut_ctorName : sliceWritten fixture ⟨"a.yu",10,443,444⟩ "A" := by
  exact raw_slice 10 443 444 "A" (by decide) (by decide) (by cbv)

theorem cut_callback : sliceWritten fixture ⟨"a.yu",9,428,434⟩ "E::o()" := by
  exact raw_slice 9 428 434 "E::o()" (by decide) (by decide) (by cbv)

theorem cut_family : sliceWritten fixture ⟨"a.yu",8,392,393⟩ "E" := by
  exact raw_slice 8 392 393 "E" (by decide) (by decide) (by cbv)

theorem cut_operation : sliceWritten fixture ⟨"a.yu",8,403,404⟩ "o" := by
  exact raw_slice 8 403 404 "o" (by decide) (by decide) (by cbv)

theorem cut_leftRole : sliceWritten fixture ⟨"a.yu",1,17,18⟩ "L" := by
  exact raw_slice 1 17 18 "L" (by decide) (by decide) (by cbv)

theorem cut_leftMethod : sliceWritten fixture ⟨"a.yu",1,48,49⟩ "l" := by
  exact raw_slice 1 48 49 "l" (by decide) (by decide) (by cbv)

theorem cut_rightRole : sliceWritten fixture ⟨"a.yu",2,86,87⟩ "R" := by
  exact raw_slice 2 86 87 "R" (by decide) (by decide) (by cbv)

theorem cut_rightMethod : sliceWritten fixture ⟨"a.yu",2,117,118⟩ "r" := by
  exact raw_slice 2 117 118 "r" (by decide) (by decide) (by cbv)

theorem cut_parentRole : sliceWritten fixture ⟨"a.yu",3,155,156⟩ "P" := by
  exact raw_slice 3 155 156 "P" (by decide) (by decide) (by cbv)

theorem cut_parentMethod : sliceWritten fixture ⟨"a.yu",3,193,194⟩ "p" := by
  exact raw_slice 3 193 194 "p" (by decide) (by decide) (by cbv)

theorem cut_leftImpl : sliceWritten fixture ⟨"a.yu",4,210,211⟩ "L" := by
  exact raw_slice 4 210 211 "L" (by decide) (by decide) (by cbv)

theorem cut_rightImpl : sliceWritten fixture ⟨"a.yu",5,220,221⟩ "R" := by
  exact raw_slice 5 220 221 "R" (by decide) (by decide) (by cbv)

theorem cut_parentImpl : sliceWritten fixture ⟨"a.yu",6,230,231⟩ "P" := by
  exact raw_slice 6 230 231 "P" (by decide) (by decide) (by cbv)

theorem cut_implMethod : sliceWritten fixture ⟨"a.yu",6,340,341⟩ "p" := by
  exact raw_slice 6 340 341 "p" (by decide) (by decide) (by cbv)

#print axioms cut_receiver
#print axioms cut_implMethod
end C656Slices
