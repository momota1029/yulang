import OrdinaryArgData

open C656OrdinaryData C656OrdinaryBytes
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653


namespace C656OrdinaryArgument

set_option maxRecDepth 15000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 2000000
attribute [local cbv_eval] String.contains_char_eq

private theorem failed_initial_frame (s pref suf : String) {a b : Char}
    (hs : s.toList.head? = some a) (hp : pref.toList.head? = some b) (different : a ≠ b) :
    unframe s pref suf = none := by
  have none : stripListPrefix pref.toList s.toList = none := by
    unfold stripListPrefix
    split
    · rename_i ok
      have eq := beq_iff_eq.mp ok
      cases xs : s.toList with
      | nil => simp [xs] at hs
      | cons x xs =>
        cases ys : pref.toList with
        | nil => simp [ys] at hp
        | cons y ys =>
          simp only [xs,ys,List.head?_cons,Option.some.injEq] at hs hp
          simp only [xs,ys,List.length_cons,List.take_succ_cons,List.cons.injEq] at eq
          exact (different (hs.symm.trans (eq.1.trans hp))).elim
    · rfl
  simp only [unframe,Option.bind_eq_bind,none,Option.bind_none]

private theorem readConstructionAt1 : readConstruction (blockAt 1).text = none := by
  have failed : unframe (blockAt 1).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt2 : readConstruction (blockAt 2).text = none := by
  have failed : unframe (blockAt 2).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt3 : readConstruction (blockAt 3).text = none := by
  have failed : unframe (blockAt 3).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt4 : readConstruction (blockAt 4).text = none := by
  have failed : unframe (blockAt 4).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt5 : readConstruction (blockAt 5).text = none := by
  have failed : unframe (blockAt 5).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt6 : readConstruction (blockAt 6).text = none := by
  have failed : unframe (blockAt 6).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt7 : readConstruction (blockAt 7).text = none := by
  have failed : unframe (blockAt 7).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt8 : readConstruction (blockAt 8).text = none := by
  have failed : unframe (blockAt 8).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt9 : readConstruction (blockAt 9).text = none := by
  have failed : unframe (blockAt 9).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 's') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt10 : readConstruction (blockAt 10).text = none := by
  have failed : unframe (blockAt 10).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt11 : readConstruction (blockAt 11).text = none := by
  cbv
private theorem readConstructionAt12 : readConstruction (blockAt 12).text = some ("x","A","f","f") := by
  cbv
private theorem readConstructionAt13 : readConstruction (blockAt 13).text = none := by
  cbv
private theorem readDeclarationAt1 : readDeclaration (blockAt 1).text = none := by
  have failed : unframe (blockAt 1).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt2 : readDeclaration (blockAt 2).text = none := by
  have failed : unframe (blockAt 2).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt3 : readDeclaration (blockAt 3).text = none := by
  have failed : unframe (blockAt 3).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt4 : readDeclaration (blockAt 4).text = none := by
  have failed : unframe (blockAt 4).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt5 : readDeclaration (blockAt 5).text = none := by
  have failed : unframe (blockAt 5).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt6 : readDeclaration (blockAt 6).text = none := by
  have failed : unframe (blockAt 6).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt7 : readDeclaration (blockAt 7).text = none := by
  have failed : unframe (blockAt 7).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt8 : readDeclaration (blockAt 8).text = none := by
  have failed : unframe (blockAt 8).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt9 : readDeclaration (blockAt 9).text = some ("A","r","f") := by
  cbv
private theorem readDeclarationAt10 : readDeclaration (blockAt 10).text = none := by
  have failed : unframe (blockAt 10).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt11 : readDeclaration (blockAt 11).text = none := by
  have failed : unframe (blockAt 11).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt12 : readDeclaration (blockAt 12).text = none := by
  have failed : unframe (blockAt 12).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt13 : readDeclaration (blockAt 13).text = none := by
  have failed : unframe (blockAt 13).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt1 : readCallback (blockAt 1).text = none := by
  have failed : unframe (blockAt 1).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt2 : readCallback (blockAt 2).text = none := by
  have failed : unframe (blockAt 2).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt3 : readCallback (blockAt 3).text = none := by
  have failed : unframe (blockAt 3).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt4 : readCallback (blockAt 4).text = none := by
  have failed : unframe (blockAt 4).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt5 : readCallback (blockAt 5).text = none := by
  have failed : unframe (blockAt 5).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt6 : readCallback (blockAt 6).text = none := by
  have failed : unframe (blockAt 6).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt7 : readCallback (blockAt 7).text = none := by
  have failed : unframe (blockAt 7).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt8 : readCallback (blockAt 8).text = none := by
  have failed : unframe (blockAt 8).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt9 : readCallback (blockAt 9).text = none := by
  have failed : unframe (blockAt 9).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 's') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt10 : readCallback (blockAt 10).text = none := by
  have failed : unframe (blockAt 10).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt11 : readCallback (blockAt 11).text = some ("f",callbackBody) := by
  cbv
private theorem readCallbackAt12 : readCallback (blockAt 12).text = none := by
  cbv
private theorem readCallbackAt13 : readCallback (blockAt 13).text = none := by
  cbv
private theorem readActAt1 : readAct (blockAt 1).text = none := by
  have failed : unframe (blockAt 1).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt2 : readAct (blockAt 2).text = none := by
  have failed : unframe (blockAt 2).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt3 : readAct (blockAt 3).text = none := by
  have failed : unframe (blockAt 3).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt4 : readAct (blockAt 4).text = none := by
  have failed : unframe (blockAt 4).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt5 : readAct (blockAt 5).text = none := by
  have failed : unframe (blockAt 5).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt6 : readAct (blockAt 6).text = none := by
  have failed : unframe (blockAt 6).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt7 : readAct (blockAt 7).text = none := by
  have failed : unframe (blockAt 7).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt8 : readAct (blockAt 8).text = none := by
  have failed : unframe (blockAt 8).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt9 : readAct (blockAt 9).text = none := by
  have failed : unframe (blockAt 9).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 's') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt10 : readAct (blockAt 10).text = some ("E","o") := by
  cbv
private theorem readActAt11 : readAct (blockAt 11).text = none := by
  have failed : unframe (blockAt 11).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt12 : readAct (blockAt 12).text = none := by
  have failed : unframe (blockAt 12).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readActAt13 : readAct (blockAt 13).text = none := by
  have failed : unframe (blockAt 13).text "act " ": () -> bool" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 'a') rfl rfl (by decide)
  simp only [readAct,Option.bind_eq_bind,failed,Option.bind_none]
private theorem before_blocks : root.core.dropLast =
  [blockAt 1,blockAt 2,blockAt 3,blockAt 4,blockAt 5,blockAt 6,blockAt 7,blockAt 8,blockAt 9,blockAt 10,blockAt 11,blockAt 12,blockAt 13] := rfl

theorem construction :
    (readsAt readConstruction root.core.dropLast).filter (fun x => x.2.1 == "x") =
      [(blockAt 12,"x","A","f","f")] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readConstructionAt1,readConstructionAt2,readConstructionAt3,readConstructionAt4,readConstructionAt5,readConstructionAt6,readConstructionAt7,readConstructionAt8,readConstructionAt9,readConstructionAt10,readConstructionAt11,readConstructionAt12,readConstructionAt13]
  rfl

theorem declaration :
    (readsAt readDeclaration root.core.dropLast).filter (fun x => x.2.1 == "A") =
      [(blockAt 9,"A","r","f")] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readDeclarationAt1,readDeclarationAt2,readDeclarationAt3,readDeclarationAt4,readDeclarationAt5,readDeclarationAt6,readDeclarationAt7,readDeclarationAt8,readDeclarationAt9,readDeclarationAt10,readDeclarationAt11,readDeclarationAt12,readDeclarationAt13]
  rfl

theorem callback :
    (readsAt readCallback root.core.dropLast).filter (fun x => x.2.1 == "f") =
      [(blockAt 11,"f",callbackBody)] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readCallbackAt1,readCallbackAt2,readCallbackAt3,readCallbackAt4,readCallbackAt5,readCallbackAt6,readCallbackAt7,readCallbackAt8,readCallbackAt9,readCallbackAt10,readCallbackAt11,readCallbackAt12,readCallbackAt13]
  rfl

theorem operation : OperationWritten root.core.dropLast callbackBody op := by
  refine ⟨rfl,?_⟩
  change (readsAt readAct root.core.dropLast).filter (fun x => x.2.1 == "E") = [(blockAt 10,"E","o")]
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readActAt1,readActAt2,readActAt3,readActAt4,readActAt5,readActAt6,readActAt7,readActAt8,readActAt9,readActAt10,readActAt11,readActAt12,readActAt13]
  rfl

end C656OrdinaryArgument
