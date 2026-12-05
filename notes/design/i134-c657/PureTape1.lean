import PureBlockData

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C656FramedFiles
namespace C657Pure
set_option maxRecDepth 24000
set_option cbv.maxSteps 19000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

theorem window5 : IsOriginalBlock entryFile (atBlock 5) :=
  entry_cut 5 213 221 "impl L e" (by decide) (by decide) (by cbv)

theorem window6 : IsOriginalBlock entryFile (atBlock 6) :=
  entry_cut 6 223 231 "impl R e" (by decide) (by decide) (by cbv)

theorem window7 : IsOriginalBlock entryFile (atBlock 7) :=
  entry_cut 7 233 358 "impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t" (by decide) (by decide) (by cbv)

theorem window8 : IsOriginalBlock entryFile (atBlock 8) :=
  entry_cut 8 360 396 "role V 'x 'y:\n    our x.v: 'y -> str" (by decide) (by decide) (by cbv)

theorem window9 : IsOriginalBlock entryFile (atBlock 9) :=
  entry_cut 9 398 432 "struct A 'r { f: () -> ['r] bool }" (by decide) (by decide) (by cbv)

end C657Pure
