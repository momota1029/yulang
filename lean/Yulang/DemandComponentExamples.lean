import Yulang.DemandDecide
import Yulang.DemandComponentCost
import Yulang.DemandGraph

/-!
Regressions inspect the symbolic decision itself, including cases in
which the ordinary search would also give the correct answer.
-/
namespace Yulang.Demand.ComponentExamples

open RecursiveEffects SignedStructural
open Inference (Comp)
open Components

private abbrev M := model 1 Nat
private abbrev E := Expr Unit Nat (Fin 1)
private abbrev T := Ty 1 Nat
private abbrev C := Comp M
private abbrev P := Plan C
private def sig : Unit → Signature M Nat := fun _ => ⟨7, [], .base .int, .base .int⟩
private def int : T := .base .int
private def str : T := .base .str
private def bool : T := .base .bool
private def raw : Directed.Row 1 Nat := [Directed.raw 7]
private def debt : RowInference.Boundary Nat (Fin 1) := .release 0 (fun _ => false)
private def owing := raw.map (Directed.release 0 (fun _ => false))
private def arr (a b : T) : T := .arrow a [] b []
private def two (x y r : T) := arr x (arr y r)
private def ask (t : T) : P := .require 0 (t, [])
private def direct (body : E) (t : T) :=
  Spine.tryBody sig .full ⟨8, none⟩ (.lam body) [] (ask t)
private def run (e : E) (t : T) :=
  (Symbolic.automatic sig .full ⟨8, some 4⟩ e (t, [])).decided

private def xy : E := .pair (.var 1) (.var 0)
private def xyTy := two int str (.pair int str)
private def yxTy := two str int (.pair str int)
private def bad := two str int (.pair int str)
private def either : T := .union xyTy yxTy
private def both : T := .inter xyTy yxTy

#guard direct xy xyTy == some true
#guard direct xy bad == some false
#guard direct xy both == some false
#guard direct xy either == some true
#guard direct xy (.inter either xyTy) == some true
#guard direct xy (.union bad (two int str (.pair str int))) == some false
#guard direct xy (.inter (two int str (.pair (.union int str) (.union int str)))
  (two str int (.pair (.union int str) (.union int str)))) == some true
#guard direct xy (arr int .top) == none
#guard direct xy (.union (arr int .top) bad) == none
#guard direct xy (.inter (arr int .top) xyTy) == some true
#guard direct xy int == some false
#guard direct (.var 2) either == none
#guard direct (.app (.var 1) (.var 0)) either == none
#guard run (.lam (.lam xy)) both == some false
#guard run (.lam (.lam xy)) either == some true
#guard run (.lam (.lam xy)) (arr int .top) == some true
#guard run (.lam (.lam (.var 2))) (arr int .top) == some false

-- Two uses of the same value must agree even through a direct application.
private def twice : E := .app (.lam (.pair (.var 0) (.var 0))) (.lam (.lam xy))
#guard run twice (.pair either xyTy) == some true
#guard run twice (.pair xyTy yxTy) == some false
#guard (Spine.method sig .full ⟨0, some 3⟩).tryShared (.lam (.lam xy)) []
  (.joint (ask xyTy) (ask yxTy)) == some false
#guard (Spine.method sig .full ⟨0, some 3⟩).tryShared (.lam (.lam xy)) []
  (ask xyTy) == none

-- Inputs consume the right binder. Intermediate lambda creation is pure.
private def effectful (a b r : Directed.Row 1 Nat) : T :=
  .arrow int a (.arrow str b int r) raw
#guard direct (.var 1) (effectful raw [] []) == some false
#guard direct (.var 1) (effectful [] raw []) == some true
#guard direct (.var 1) (effectful raw [] raw) == some true
#guard direct (.boundary debt (.var 1)) (effectful raw [] owing) == some true
#guard direct (.boundary debt (.var 1)) (effectful raw [] raw) == some false
#guard direct (.request () (.var 1)) (effectful [] [] []) == some false
#guard direct (.request () (.var 1)) (effectful [] [] raw) == some true
#guard direct (.handler () (.request () (.var 1)) (.var 0) (.var 0)) xyTy == some false
#guard direct (.handler () (.request () (.var 1)) (.var 0) (.var 0))
  (two int str int) == some true
#guard direct (.letE (.var 1) (.pair (.var 0) (.var 1))) xyTy == some true
#guard direct (.branch (.lit .bool) (.var 1) (.var 0)) (two int str int) == some false
#guard Spine.tryBody sig .full ⟨0, none⟩ (.lam (.app (.var 2) (.var 1)))
  [some (arr int bool, [])] (ask (two int str bool)) == some true
#guard Spine.tryBody sig .full ⟨0, none⟩ (.lam (.app (.var 2) (.var 1)))
  [none] (ask (two int str bool)) == none
#guard Spine.tryBody sig .full ⟨0, none⟩ (.lam (.lam (.var 2))) []
  (ask (arr int (two str bool int))) == some true
#guard Spine.tryBody sig .full ⟨0, none⟩ (.lam (.lam (.var 2))) []
  (ask (arr bool (two str int int))) == some false

-- Reification opens exactly one fork per pair choice in the body.
private def products : T := .union (.pair int str) (.pair str int)
private def pick : P := .fork fun _ => ask (two int str products)
#guard Spine.tryBody sig .full ⟨2, none⟩ (.lam xy) [] pick == none
#guard Spine.tryBody sig .full ⟨3, none⟩ (.lam xy) [] pick == some true
#guard Spine.tryBody sig .full ⟨8, none⟩ (.lam xy) [] (.need fun _ => ask xyTy) == none
#guard Spine.tryBody sig .full ⟨8, none⟩ (.lam xy) []
  (.joint (.require 1 (int, [])) (ask xyTy)) == none

private abbrev Q := Circuit (Bound (Fin 4) C)
private def lo (i : Fin 4) (t : T) : Q := .atom (.lo i (t, []))
private def hi (i : Fin 4) (t : T) : Q := .atom (.hi i (t, []))
private def count (p : Q) := (parts single p).length
private def bridge : Q := .either (hi 1 str) (lo 2 int)
private def span : Q := .both (lo 1 int) (.both (hi 2 str) bridge)

-- Shared slots need no coupling if the opposite bounds agree.
#guard count (.both (lo 1 int) (hi 1 int)) == 2
#guard count (.both (lo 1 int) (hi 1 bool)) == 1
#guard count (.both (lo 1 int) (lo 1 str)) == 2
#guard count span == 1
#guard count (.both span (lo 3 bool)) == 2
#guard !solve single_routes span
#guard count (.both bridge (.either (lo 1 int) (hi 2 str))) == 1
#guard solve single_routes (.both bridge (.either (lo 1 int) (hi 2 str)))
#guard count (.either (.both (lo 1 str) (hi 1 str)) (.both (lo 2 bool) (hi 2 bool))) == 1

private def next : Fin 4 → List (Fin 4)
  | 0 => [1]
  | 1 => [0, 2]
  | _ => []
private def chain : Q := .both (lo 0 int) (.both (hi 2 str) (hi 3 bool))
#guard solve single_routes chain
#guard !solve (destinations_routes (.graph next)) chain
#guard (parts (destinations (.graph next)) chain).length == 2
#guard solve (destinations_routes (.graph next)) (.both (hi 0 int) (lo 2 str))
#guard !solve (destinations_routes (.graph next)) (.both (hi 0 int) (lo 1 str))

private def mixed : Q := .both (.atom (.lo 1 (.bottom, raw))) (hi 1 .top)
#guard mixed.trim.atomCount == 2
#guard !solve single_routes mixed.trim
#guard (Circuit.both (lo 0 .bottom) (hi 1 .top)).trim.atomCount == 0
#guard (Circuit.trim (lo 1 int)).atomCount == 1
#guard (Circuit.trim (.either (lo 0 .bottom) (hi 1 int))).atomCount == 0

-- A pending table cannot hide a later independent contradiction.
private def coupled : Q :=
  .both (.either (lo 0 int) (lo 0 str)) (.either (hi 0 int) (hi 0 str))
#guard Components.decide single_routes (some 1) coupled == none
#guard Components.decide single_routes (some 2) coupled == some true
#guard Components.decide single_routes (some 1) (.both coupled span) == none
#guard Components.decide single_routes (some 1) (.both coupled (.both (lo 3 int) (hi 3 str))) ==
  some false
#guard Components.decide single_routes (some 1) (.either coupled (lo 2 int)) == some true
#guard Components.decide single_routes (some 0) (ComponentScale.problem 8) == some false

-- A mandatory fact can couple many otherwise independent choices.
-- Once that fact has ruled out the incompatible alternatives, keep
-- only the surviving requirements. Do not mix rows or directions.
private def forced : Q := .both (lo 0 int)
  (.both (.either (hi 0 str) (lo 1 int)) (.either (hi 0 bool) (lo 2 str)))
#guard count forced == 1
#guard count (Fixed.discharge forced) == 2
#guard (Fixed.discharge forced).atomCount == 2
#guard Spine.decide (some 0) forced == some true
#guard Spine.decide (some 0) (.both forced (hi 2 int)) == some false
#guard Spine.decide (some 0) (.both (hi 0 int) (.either (lo 0 str) (lo 0 bool))) == some false
#guard Spine.decide (some 0) mixed == some false
#guard Spine.decide (some 0) (.both mixed (.either (lo 1 str) (hi 0 str))) == some false
#guard Spine.decide (some 0) (.both (hi 0 int) (.either (lo 1 str) (lo 0 bool))) == some true
#guard Spine.decide (some 0) (.both (hi 1 int)
  (.either (.atom (.lo 1 (int, raw))) (lo 1 str))) == some false

end Yulang.Demand.ComponentExamples
