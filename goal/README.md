# Statement-first pure core

This standalone Lake project uses Lean 4.35.0. The frozen specification defines
the pure declarative typing relation and the soundness, completeness, and
principality obligations for inference. [The design note](../notes/design/statement-first-2026-12-08/README.md)
records the scope and source decisions.

## Prover rules

- Treat the old `lean/` project as read-only reference material. Provers may
  copy proofs from it into free files in `goal/`. No module in `goal/` may
  import a module from `lean/`.
- Freeze `goal/Goal/Spec.lean`, `goal/Goal/Main.lean`, `goal/lakefile*`, and
  `goal/lean-toolchain`. The owner is responsible for changes to those files.
  Provers work in `Goal/Impl.lean` and other free files. To propose a proof of
  `main`, put the proof in a free file for the owner to review.
- Keep `Impl.infer` computable. The inference path must pass Lean's termination
  check and cannot use `Classical.choice`, `Classical.propDecidable`, or
  `sorryAx`. Classical logic is allowed in proofs.
- `Spec.lean` may depend only on Lean core or Std. `Main.lean` imports
  `Goal.Spec` and `Goal.Impl`.

### Frozen SHA-256 hashes

From the repository root, run `sha256sum goal/Goal/Spec.lean goal/Goal/Main.lean goal/lakefile* goal/lean-toolchain`
before and after prover work and compare with these hashes.

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  goal/Goal/Spec.lean
34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  goal/Goal/Main.lean
f3c48418ad40260650ff678dbd4c37d8c5c8c15389a73bf221cc38644c133713  goal/lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal/lean-toolchain
```

## Demand order under cast extensions

The producer order compares all demands under every possible future cast
table. A library can be inferred before its caller's casts are known. The
comparison preserves distinctions a later cast declaration can expose.
An expected base or nominal head accepts an identical head or one with a
direct cast to it. Every member of a producer union must meet the demand.
[Type order §4.7b](../spec/04-types.md#L286-L307) · [Union cast rule §6.5](../spec/06-roles.md#L355-L365)

A table containing only `int → bool` separates `int | bool` from `any` (top).
The union satisfies a `bool` demand since `int` casts to `bool` and the
`bool` member already matches. Top satisfies only observationally trivial
demands. [Smoke.lean](Goal/Smoke.lean) checks the separation, the bounds
`never ≤ int | bool` and `int ≤ int | bool`, and the rejection of `any` at an
`int` demand for every cast table.

The core has no cast declarations, so `Env` keeps its existing fields and
local demand checks and demand bounds use the empty table. Subsumption and
the comparison between a parameter's demand and producer types use every
table. A solver that compares types using only the empty table can lose a
distinction needed for principality and can misjudge a subsumption step used
in completeness. Both obligations remain open for the cast-robust order.

Roles are deferred. When two or more members of a union receiver provide a
method, method resolution reports ambiguity. [Union receiver rule §6.4](../spec/06-roles.md#L319)

## Verification

From `goal/`, build and check the modules:

```sh
lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke
for module in Spec Impl Main Smoke Effects; do
  lake env lean --trust=0 -DwarningAsError=true "Goal/$module.lean" || exit
done
lake env lean --deps Goal/Spec.lean
```

The direct import is Lean's implicit `Init`. Audit the axioms, executability,
and transitive import closure with the following command from the same
directory:

```sh
lake env lean --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import Lean
import Goal.Main

#print axioms Yulang.Goal.Accepts
#print axioms Yulang.Goal.Subtype
#print axioms Yulang.Goal.Signature.Instance
#print axioms Yulang.Goal.Typing
#print axioms Yulang.Goal.Sound
#print axioms Yulang.Goal.Complete
#print axioms Yulang.Goal.Principal
#print axioms Yulang.Goal.main
#print axioms Yulang.Goal.Impl.infer

run_cmd do
  let isNoncomputable := Lean.isNoncomputable (← Lean.getEnv) `Yulang.Goal.Impl.infer
  if isNoncomputable then
    throwError "Impl.infer is noncomputable"
  Lean.logInfo m!"Impl.infer noncomputable = {isNoncomputable}"

run_cmd do
  let env ← Lean.importModules #[{ module := `Goal.Spec }] {} 0
  let deps := env.allImportedModuleNames.filter (· != `Goal.Spec)
  let libDir ← Lean.getLibDir (← Lean.findSysroot)
  let libDir ← IO.FS.realPath libDir
  for dep in deps do
    unless #[`Init, `Lean, `Std].contains dep.getRoot do
      throwError "Unexpected Spec dependency: {dep}"
    let path ← IO.FS.realPath (← Lean.findOLean dep)
    unless (libDir.toString ++ "/").isPrefixOf path.toString do
      throwError "Spec dependency outside the toolchain: {dep} at {path}"
  Lean.logInfo m!"Spec closure: {deps.size} toolchain modules under {libDir}"
LEAN
```

The closure check loads `Goal.Spec` in its own environment and requires every
dependency to resolve to a core or Std module in the pinned toolchain. It
reports 653 toolchain modules. The current `Impl.infer` has no axiom dependencies,
is computable, and returns `untypable` in all four smoke evaluations.
`main` depends on `propext` and `sorryAx`. Its single `sorry` is the open
proof obligation.
