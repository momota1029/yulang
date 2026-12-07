import Lean
import Yulang.I140WrittenPathAllRows674

/-!
# 宣言的判断の依存の検査

型と値に現れる定数を辿る。帰納関係についてはコンストラクタの前提も辿る。
-/
open Lean

private def usedBy (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := [root]
  while let name :: rest := pending do
    pending := rest
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
        if let .inductInfo ind := info then
          pending := ind.ctors ++ pending
  return seen

open Dots.I140.C674 in
run_cmd do
  let env ← getEnv
  let deps := usedBy env ``meaning
  let required := [``Header, ``HeadDeclared, ``Resolves, ``Reach.step,
    ``BindingAt, ``SelectedDirect, ``PlainMyAt, ``ImportAt, ``Occupied,
    ``Sees, ``SeesImport, ``Binds, ``Dots.I139.C673.UniqueHit.head,
    ``familyHead, ``UpperHolds, ``EffectHolds]
  let forbidden := [``Dots.I139.C673.visibleDecls, ``Dots.I139.C673.pick,
    ``List.filter, ``List.filterMap, ``List.zipIdx,
    ``follow, ``directs, ``aliases, ``eligible, ``chooseDirect, ``chooseAlias,
    ``chooseAt, ``search, ``resolve, ``Dots.I140.C674.bind, ``BinderUpper, ``checkHeader,
    ``checkHead, ``lower, ``generate, ``runWith, ``run,
    ``Yulang.CommonRowHeadSolver.solve, ``resolve_exact]
  for name in required do
    unless deps.contains name do
      throwError "Expected dependency of meaning: {name}"
  for name in forbidden do
    if deps.contains name then
      throwError "Unexpected dependency of meaning: {name}"
  logInfo "meaning: syntax-directed dependencies found, executable dependencies absent"
