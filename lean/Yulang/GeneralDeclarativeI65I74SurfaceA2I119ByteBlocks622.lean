import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ByteScan622
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
def sourceBlocks622 : List String := ["enum seed = one","enum stone = one","enum rose = one","enum azure = one","role LeftLabel 'x:\n    type out\n    our x.left_label: () -> str","role RightLabel 'x:\n    type out\n    our x.right_label: () -> str","role PairLabel 'x:\n    type out\n    our x.make_ready: () -> out","role FinalLabel 'x:\n    our x.finish: () -> str","impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"","impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"","impl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"","impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one","impl FinalLabel azure:\n    our x.finish u = \"wrong-head\"","impl FinalLabel rose:\n    our x.finish u = \"released\"","my prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()"]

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


theorem starts622 (s p : String) : s.startsWith p = decide (p.toList <+: s.toList) := by
  rw [Bool.eq_iff_iff]
  simpa only [decide_eq_true_eq] using (String.startsWith_string_iff (s:=s) (pat:=p))

theorem block622_0 : parseBlock "enum seed = one" = some [.enum "seed" "one"] := by
  have split : splitAll "enum seed = one" "\n" = ["enum seed = one"] := by rfl
  have r : "enum seed = one".startsWith "role " = false := by rw [starts622]; decide
  have i : "enum seed = one".startsWith "impl " = false := by rw [starts622]; decide
  have e : "enum seed = one".startsWith "enum " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,e,List.isEmpty_nil,Bool.true_and,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem block622_1 : parseBlock "enum stone = one" = some [.enum "stone" "one"] := by
  have split : splitAll "enum stone = one" "\n" = ["enum stone = one"] := by rfl
  have r : "enum stone = one".startsWith "role " = false := by rw [starts622]; decide
  have i : "enum stone = one".startsWith "impl " = false := by rw [starts622]; decide
  have e : "enum stone = one".startsWith "enum " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,e,List.isEmpty_nil,Bool.true_and,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem block622_2 : parseBlock "enum rose = one" = some [.enum "rose" "one"] := by
  have split : splitAll "enum rose = one" "\n" = ["enum rose = one"] := by rfl
  have r : "enum rose = one".startsWith "role " = false := by rw [starts622]; decide
  have i : "enum rose = one".startsWith "impl " = false := by rw [starts622]; decide
  have e : "enum rose = one".startsWith "enum " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,e,List.isEmpty_nil,Bool.true_and,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem block622_3 : parseBlock "enum azure = one" = some [.enum "azure" "one"] := by
  have split : splitAll "enum azure = one" "\n" = ["enum azure = one"] := by rfl
  have r : "enum azure = one".startsWith "role " = false := by rw [starts622]; decide
  have i : "enum azure = one".startsWith "impl " = false := by rw [starts622]; decide
  have e : "enum azure = one".startsWith "enum " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,e,List.isEmpty_nil,Bool.true_and,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem block622_4 : parseBlock "role LeftLabel 'x:\n    type out\n    our x.left_label: () -> str" = some [.role leftRole] := by
  have split : splitAll "role LeftLabel 'x:\n    type out\n    our x.left_label: () -> str" "\n" = ["role LeftLabel 'x:","    type out","    our x.left_label: () -> str"] := by rfl
  have r : "role LeftLabel 'x:".startsWith "role " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,ite_true]
  rfl

theorem block622_5 : parseBlock "role RightLabel 'x:\n    type out\n    our x.right_label: () -> str" = some [.role rightRole] := by
  have split : splitAll "role RightLabel 'x:\n    type out\n    our x.right_label: () -> str" "\n" = ["role RightLabel 'x:","    type out","    our x.right_label: () -> str"] := by rfl
  have r : "role RightLabel 'x:".startsWith "role " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,ite_true]
  rfl

theorem block622_6 : parseBlock "role PairLabel 'x:\n    type out\n    our x.make_ready: () -> out" = some [.role pairRole] := by
  have split : splitAll "role PairLabel 'x:\n    type out\n    our x.make_ready: () -> out" "\n" = ["role PairLabel 'x:","    type out","    our x.make_ready: () -> out"] := by rfl
  have r : "role PairLabel 'x:".startsWith "role " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,ite_true]
  rfl

theorem block622_7 : parseBlock "role FinalLabel 'x:\n    our x.finish: () -> str" = some [.role finalRole] := by
  have split : splitAll "role FinalLabel 'x:\n    our x.finish: () -> str" "\n" = ["role FinalLabel 'x:","    our x.finish: () -> str"] := by rfl
  have r : "role FinalLabel 'x:".startsWith "role " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,ite_true]
  rfl

theorem block622_8 : parseBlock "impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"" = some [.impl leftStone] := by
  have split : splitAll "impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"" "\n" = ["impl LeftLabel stone:","    type out = azure","    our x.left_label u = \"stone\""] := by rfl
  have r : "impl LeftLabel stone:".startsWith "role " = false := by rw [starts622]; decide
  have i : "impl LeftLabel stone:".startsWith "impl " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,Bool.false_eq_true,ite_true,ite_false]
  simp only [parseImpl,parseRhs,starts622]
  rfl

theorem block622_9 : parseBlock "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"" = some [.impl leftSeed] := by
  have split : splitAll "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"" "\n" = ["impl LeftLabel seed:","    type out = rose","    our x.left_label u = \"左\""] := by rfl
  have r : "impl LeftLabel seed:".startsWith "role " = false := by rw [starts622]; decide
  have i : "impl LeftLabel seed:".startsWith "impl " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,Bool.false_eq_true,ite_true,ite_false]
  simp only [parseImpl,parseRhs,starts622]
  rfl

theorem block622_10 : parseBlock "impl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"" = some [.impl rightSeed] := by
  have split : splitAll "impl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"" "\n" = ["impl RightLabel seed:","    type out = azure","    our x.right_label u = \"right\""] := by rfl
  have r : "impl RightLabel seed:".startsWith "role " = false := by rw [starts622]; decide
  have i : "impl RightLabel seed:".startsWith "impl " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,Bool.false_eq_true,ite_true,ite_false]
  simp only [parseImpl,parseRhs,starts622]
  rfl

theorem block622_12 : parseBlock "impl FinalLabel azure:\n    our x.finish u = \"wrong-head\"" = some [.impl finalAzure] := by
  have split : splitAll "impl FinalLabel azure:\n    our x.finish u = \"wrong-head\"" "\n" = ["impl FinalLabel azure:","    our x.finish u = \"wrong-head\""] := by rfl
  have r : "impl FinalLabel azure:".startsWith "role " = false := by rw [starts622]; decide
  have i : "impl FinalLabel azure:".startsWith "impl " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,Bool.false_eq_true,ite_true,ite_false]
  simp only [parseImpl,parseRhs,starts622]
  rfl

theorem block622_13 : parseBlock "impl FinalLabel rose:\n    our x.finish u = \"released\"" = some [.impl finalRose] := by
  have split : splitAll "impl FinalLabel rose:\n    our x.finish u = \"released\"" "\n" = ["impl FinalLabel rose:","    our x.finish u = \"released\""] := by rfl
  have r : "impl FinalLabel rose:".startsWith "role " = false := by rw [starts622]; decide
  have i : "impl FinalLabel rose:".startsWith "impl " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,Bool.false_eq_true,ite_true,ite_false]
  simp only [parseImpl,parseRhs,starts622]
  rfl

theorem block622_14 : parseBlock "my prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()" = some [.call makeCall,.call finishCall] := by
  have split : splitAll "my prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()" "\n" = ["my prepared = [seed::one].make_ready ()","my finalized = prepared.finish ()"] := by rfl
  have r : "my prepared = [seed::one].make_ready ()".startsWith "role " = false := by rw [starts622]; decide
  have i : "my prepared = [seed::one].make_ready ()".startsWith "impl " = false := by rw [starts622]; decide
  have e : "my prepared = [seed::one].make_ready ()".startsWith "enum " = false := by rw [starts622]; decide
  have m : "my prepared = [seed::one].make_ready ()".startsWith "my " = true := by rw [starts622]; decide
  simp only [parseBlock,split,r,i,e,m,Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
  rfl


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
