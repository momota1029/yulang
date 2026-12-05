import PureLoader
import OrdinaryArgData


open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653


namespace C657Pure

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

private theorem readConstructionAt1 : readConstruction (atBlock 1).text = none := by
  have failed : unframe (atBlock 1).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt2 : readConstruction (atBlock 2).text = none := by
  have failed : unframe (atBlock 2).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt3 : readConstruction (atBlock 3).text = none := by
  have failed : unframe (atBlock 3).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt4 : readConstruction (atBlock 4).text = none := by
  have failed : unframe (atBlock 4).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt5 : readConstruction (atBlock 5).text = none := by
  have failed : unframe (atBlock 5).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt6 : readConstruction (atBlock 6).text = none := by
  have failed : unframe (atBlock 6).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt7 : readConstruction (atBlock 7).text = none := by
  have failed : unframe (atBlock 7).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt8 : readConstruction (atBlock 8).text = none := by
  have failed : unframe (atBlock 8).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt9 : readConstruction (atBlock 9).text = none := by
  have failed : unframe (atBlock 9).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 's') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt10 : readConstruction (atBlock 10).text = none := by
  have failed : unframe (atBlock 10).text "my " " }" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 'm') rfl rfl (by decide)
  simp only [readConstruction,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readConstructionAt11 : readConstruction (atBlock 11).text = none := by
  cbv
private theorem readConstructionAt12 : readConstruction (atBlock 12).text = some ("x","A","f","f") := by
  cbv
private theorem readConstructionAt13 : readConstruction (atBlock 13).text = none := by
  cbv
private theorem readDeclarationAt1 : readDeclaration (atBlock 1).text = none := by
  have failed : unframe (atBlock 1).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt2 : readDeclaration (atBlock 2).text = none := by
  have failed : unframe (atBlock 2).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt3 : readDeclaration (atBlock 3).text = none := by
  have failed : unframe (atBlock 3).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt4 : readDeclaration (atBlock 4).text = none := by
  have failed : unframe (atBlock 4).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt5 : readDeclaration (atBlock 5).text = none := by
  have failed : unframe (atBlock 5).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt6 : readDeclaration (atBlock 6).text = none := by
  have failed : unframe (atBlock 6).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt7 : readDeclaration (atBlock 7).text = none := by
  have failed : unframe (atBlock 7).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt8 : readDeclaration (atBlock 8).text = none := by
  have failed : unframe (atBlock 8).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt9 : readDeclaration (atBlock 9).text = some ("A","r","f") := by
  cbv
private theorem readDeclarationAt10 : readDeclaration (atBlock 10).text = none := by
  have failed : unframe (atBlock 10).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt11 : readDeclaration (atBlock 11).text = none := by
  have failed : unframe (atBlock 11).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt12 : readDeclaration (atBlock 12).text = none := by
  have failed : unframe (atBlock 12).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readDeclarationAt13 : readDeclaration (atBlock 13).text = none := by
  have failed : unframe (atBlock 13).text "struct " " }" = none :=
    failed_initial_frame _ _ _ (a := 'm') (b := 's') rfl rfl (by decide)
  simp only [readDeclaration,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt1 : readCallback (atBlock 1).text = none := by
  have failed : unframe (atBlock 1).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'e') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt2 : readCallback (atBlock 2).text = none := by
  have failed : unframe (atBlock 2).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt3 : readCallback (atBlock 3).text = none := by
  have failed : unframe (atBlock 3).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt4 : readCallback (atBlock 4).text = none := by
  have failed : unframe (atBlock 4).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt5 : readCallback (atBlock 5).text = none := by
  have failed : unframe (atBlock 5).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt6 : readCallback (atBlock 6).text = none := by
  have failed : unframe (atBlock 6).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt7 : readCallback (atBlock 7).text = none := by
  have failed : unframe (atBlock 7).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'i') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt8 : readCallback (atBlock 8).text = none := by
  have failed : unframe (atBlock 8).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'r') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt9 : readCallback (atBlock 9).text = none := by
  have failed : unframe (atBlock 9).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 's') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt10 : readCallback (atBlock 10).text = none := by
  have failed : unframe (atBlock 10).text "my " "" = none :=
    failed_initial_frame _ _ _ (a := 'a') (b := 'm') rfl rfl (by decide)
  simp only [readCallback,Option.bind_eq_bind,failed,Option.bind_none]
private theorem readCallbackAt11 : readCallback (atBlock 11).text = some ("f",BodyRow.pure) := by
  cbv
private theorem readCallbackAt12 : readCallback (atBlock 12).text = none := by
  cbv
private theorem readCallbackAt13 : readCallback (atBlock 13).text = none := by
  cbv
private theorem before_blocks : root.core.dropLast =
  [atBlock 1,atBlock 2,atBlock 3,atBlock 4,atBlock 5,atBlock 6,atBlock 7,atBlock 8,atBlock 9,atBlock 10,atBlock 11,atBlock 12,atBlock 13] := rfl

theorem construction :
    (readsAt readConstruction root.core.dropLast).filter (fun x => x.2.1 == "x") =
      [(atBlock 12,"x","A","f","f")] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readConstructionAt1,readConstructionAt2,readConstructionAt3,readConstructionAt4,readConstructionAt5,readConstructionAt6,readConstructionAt7,readConstructionAt8,readConstructionAt9,readConstructionAt10,readConstructionAt11,readConstructionAt12,readConstructionAt13]
  rfl

theorem declaration :
    (readsAt readDeclaration root.core.dropLast).filter (fun x => x.2.1 == "A") =
      [(atBlock 9,"A","r","f")] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readDeclarationAt1,readDeclarationAt2,readDeclarationAt3,readDeclarationAt4,readDeclarationAt5,readDeclarationAt6,readDeclarationAt7,readDeclarationAt8,readDeclarationAt9,readDeclarationAt10,readDeclarationAt11,readDeclarationAt12,readDeclarationAt13]
  rfl

theorem callback :
    (readsAt readCallback root.core.dropLast).filter (fun x => x.2.1 == "f") =
      [(atBlock 11,"f",BodyRow.pure)] := by
  simp only [before_blocks,readsAt,List.filterMap_cons,List.filterMap_nil,Option.map_none,Option.map_some,readCallbackAt1,readCallbackAt2,readCallbackAt3,readCallbackAt4,readCallbackAt5,readCallbackAt6,readCallbackAt7,readCallbackAt8,readCallbackAt9,readCallbackAt10,readCallbackAt11,readCallbackAt12,readCallbackAt13]
  rfl


end C657Pure
