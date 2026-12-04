import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyData623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Composition622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def sourceBlocks622 : List String := ["enum seed = one","enum stone = one","enum rose = one","enum azure = one","role LeftLabel 'x:\n    type out\n    our x.left_label: () -> str","role RightLabel 'x:\n    type out\n    our x.right_label: () -> str","role PairLabel 'x:\n    type out\n    our x.make_ready: () -> out","role FinalLabel 'x:\n    our x.finish: () -> str","impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"","impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = rose::one","impl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"","impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one","impl FinalLabel azure:\n    our x.finish u = \"wrong-head\"","impl FinalLabel rose:\n    our x.finish u = \"released\"","my prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()"]

theorem sourceBlocksClean622 : ∀ b ∈ sourceBlocks622, CleanBlock622 b.toList := by
  intro b hb
  simp only [sourceBlocks622,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem fixture_spelling622 :
    positiveText = String.intercalate "\n\n" sourceBlocks622 ++ "\n" := by rfl

theorem fixture_blocks622 :
    splitAll (String.intercalate "\n\n" sourceBlocks622) "\n\n" = sourceBlocks622 :=
  split_all_good_blocks622 sourceBlocks622 (by decide) sourceBlocksClean622


theorem alteredLeftBlock : parseBlock "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = rose::one" = some [.impl leftSeed] := by
  rw [parseBlock_reflect]
  rfl

private def fixtureParsedBlocks622 : List (List Row) :=
  [[.enum "seed" "one"],[.enum "stone" "one"],[.enum "rose" "one"],[.enum "azure" "one"],
   [.role leftRole],[.role rightRole],[.role pairRole],[.role finalRole],
   [.impl leftStone],[.impl leftSeed],[.impl rightSeed],[.impl pairImpl],
   [.impl finalAzure],[.impl finalRose],[.call makeCall,.call finishCall]]

theorem fixture_blocks_map622 :
    sourceBlocks622.mapM parseBlock = some fixtureParsedBlocks622 := by
  exact mapM_block_cons622 block622_0
    (mapM_block_cons622 block622_1
    (mapM_block_cons622 block622_2
    (mapM_block_cons622 block622_3
    (mapM_block_cons622 block622_4
    (mapM_block_cons622 block622_5
    (mapM_block_cons622 block622_6
    (mapM_block_cons622 block622_7
    (mapM_block_cons622 block622_8
    (mapM_block_cons622 alteredLeftBlock
    (mapM_block_cons622 block622_10
    (mapM_block_cons622 pair_block_reflect622
    (mapM_block_cons622 block622_12
    (mapM_block_cons622 block622_13
    (mapM_block_cons622 block622_14 rfl))))))))))))))

private theorem render_composed622 : sourceText exFile = positiveText := by rfl

private theorem frame_composed622 :
    unframe positiveText "" "\n" = some (String.intercalate "\n\n" sourceBlocks622) := by
  rw [fixture_spelling622,trailing_lf_frames622]

theorem positive_assembled_bytes622 : decode positiveBytes = some exFile :=
  compose_source_decoder622 (S1.string_from_its_own_bytes positiveText)
    frame_composed622 fixture_blocks622 fixture_blocks_map622 rfl render_composed622

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
