import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiHeads631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiPorts631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def viewer : Role2 := ⟨⟨"Visit",[],"view","str",none⟩,2⟩
def good : Impl2 := ⟨"Visit",[.record "n" (.var "a"),.nominal "rose"],[],[],some ("view",.string "選ぶ")⟩
def other : Impl2 := ⟨"Visit",[.record "n" (.record "m" (.var "a")),.nominal "azure"],[],[],
  some ("view",.string "別")⟩
def file : Source2 :=
  let old := Fixtures.file true
  ⟨(old.decls.take 11).map Row2.legacy ++ [.role viewer,.impl good,.impl other],
    old.recursion,old.producer,⟨"finalized",.record "n" "loop" "prepared","view",.atom "rose" "one"⟩⟩
def proj : ProjectionAt := Fixtures.proj true
def origin : RawProducer := forgetProducer (Fixtures.prod true)

set_option maxHeartbeats 3500000 in
theorem written_projection : ProjectionWritten file.shadow proj :=
  (projection_lookup_iff file.shadow proj).mp (by decide)

theorem seed_enum : EnumWritten file.shadow "seed" "one" 0 :=
  (enum_lookup_iff file.shadow "seed" "one" 0).mp (by decide)
theorem rose_enum : EnumWritten file.shadow "rose" "one" 2 :=
  (enum_lookup_iff file.shadow "rose" "one" 2).mp (by decide)
theorem azure_enum : EnumWritten file.shadow "azure" "one" 3 :=
  (enum_lookup_iff file.shadow "azure" "one" 3).mp (by decide)
theorem pair_role : RoleWritten file.shadow "PairLabel" 6 (Fixtures.pairRole true) :=
  (role_lookup_iff file.shadow "PairLabel" 6 (Fixtures.pairRole true)).mp (by decide)
theorem left_role : RoleWritten file.shadow "LeftLabel" 4 Fixtures.leftRole :=
  (role_lookup_iff file.shadow "LeftLabel" 4 Fixtures.leftRole).mp (by decide)
theorem right_role : RoleWritten file.shadow "RightLabel" 5 Fixtures.rightRole :=
  (role_lookup_iff file.shadow "RightLabel" 5 Fixtures.rightRole).mp (by decide)

theorem pair_sole : SoleHead file.shadow (.root "make_ready") 10 :=
  (soleHead_iff file.shadow (.root "make_ready") 10).mpr (by
    exact (selected_iff file.shadow (.root "make_ready") 10).mp (by decide))
theorem left_sole : SoleHead file.shadow (.child "LeftLabel" "seed") 8 :=
  (soleHead_iff file.shadow (.child "LeftLabel" "seed") 8).mpr (by
    exact (selected_iff file.shadow (.child "LeftLabel" "seed") 8).mp (by decide))
theorem right_sole : SoleHead file.shadow (.child "RightLabel" "seed") 9 :=
  (soleHead_iff file.shadow (.child "RightLabel" "seed") 9).mpr (by
    exact (selected_iff file.shadow (.child "RightLabel" "seed") 9).mp (by decide))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
