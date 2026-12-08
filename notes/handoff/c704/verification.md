# C704 新しい純粋核の検証 (I-148)

Baseline integration e7a8e9689b2114dafbedaffed2b3592f4dc215f0; publication acd29915b1e2b995d54b0b62f98ebae641b27423 (work/dots-main, two-file overlay). Latest integration read at seal e7a8e9689b2114dafbedaffed2b3592f4dc215f0.

Frozen SHA-256 (identical before and after work):

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  goal/Goal/Spec.lean
34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  goal/Goal/Main.lean
f3c48418ad40260650ff678dbd4c37d8c5c8c15389a73bf221cc38644c133713  goal/lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal/lean-toolchain
```

The theorem line, unchanged: `theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer := by sorry`.

Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc:

1. In the exact integration overlay, `lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke`, exit 0. Original smoke cases now report ok, untypable, untypable, untypable (literal; identity; self-application; missing variable). The existing declarative self-application proof still passes.
2. Direct `lake env lean --trust=0 -DwarningAsError=true Goal/<module>.lean`, exit 0 on Spec, Order, Impl, Main, Smoke and Effects. Main explicitly suppresses the pre-existing placeholder warning; that does not constitute proof.
3. `#print axioms`: main [propext, sorryAx]; Impl.infer [propext], noncomputable=false. The two literal correctness lemmas, current successful-branch soundness, union join and intersection acceptance use propext only. One existing proof placeholder at Main.lean:11; the setting at line 9 is not a second placeholder.
4. Independent checkpoint fetched both published blobs, checked Git identity, compiled both with `-j 1 --trust=0 -DwarningAsError=true` in a separate consumer using the verified fixed Spec artifact, and ran the int/Bool/unit acceptance and missing-variable rejection guards. All exit 0.

- goal/Goal/Impl.lean 7bf2174f26c93a236c4ac63b675853d62b35abef
- goal/Goal/Order.lean b6b5efc911d36d68b214fcf19a2a11bbbe1bad74

The independently loaded Spec has 653 transitive toolchain modules, all resolving inside Lean's distribution; the checked transition changed only the two overlay sources and heartbeat.
No import from the old lean project; the four frozen files and Effects were not changed. No whole-repo legacy build or Rust check.

