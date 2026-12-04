import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteBlocks622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Reflection622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem mapM_block_cons622 {h : String} {t : List String} {a : List Row} {b : List (List Row)}
    (first : parseBlock h = some a) (rest : t.mapM parseBlock = some b) :
    (h :: t).mapM parseBlock = some (a :: b) := by
  simp [List.mapM_cons,first,rest]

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
    (mapM_block_cons622 block622_9
    (mapM_block_cons622 block622_10
    (mapM_block_cons622 pair_block_reflect622
    (mapM_block_cons622 block622_12
    (mapM_block_cons622 block622_13
    (mapM_block_cons622 block622_14 rfl))))))))))))))

theorem compose_source_decoder622 {bytes : ByteArray} {s frame : String}
    {blocks : List String} {parsed : List (List Row)} {f : File}
    (utf : String.fromUTF8? bytes = some s) (un : unframe s "" "\n" = some frame)
    (split : splitAll frame "\n\n" = blocks) (maps : blocks.mapM parseBlock = some parsed)
    (eq : parsed.flatten = f) (spell : sourceText f = s) :
    decode bytes = some f := by
  unfold decode
  simp only [utf,Option.bind_eq_bind,Option.bind_some,un,split,maps,eq,spell]
  simp

private theorem render_composed622 : sourceText exFile = positiveText := by rfl

private theorem frame_composed622 :
    unframe positiveText "" "\n" = some (String.intercalate "\n\n" sourceBlocks622) := by
  rw [fixture_spelling622,trailing_lf_frames622]

theorem positive_assembled_bytes622 : decode positiveBytes = some exFile :=
  compose_source_decoder622 (S1.string_from_its_own_bytes positiveText)
    frame_composed622 fixture_blocks622 fixture_blocks_map622 rfl render_composed622

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
