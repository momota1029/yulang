# C620 focused verification

The source packet is the branch commit linked from [the C620 report](../../dots-cycle-620.md); the text log here is from a fresh directory rebuilt from those GitHub blobs. The 28 new modules were rebuilt with the verified Lean 4.35.0 executable, one job at a time, reusing only the previously verified dependency modules. No whole-repository build, Rust parser execution, or Rust compiler validation is claimed.

From the checkout's `lean/` directory, the focused targets are:

```sh
lake build Yulang.GeneralDeclarativeI65I74SurfaceA2I118FinalControls620 --wfail
lake env lean --trust=0 -DwarningAsError=true Audit/I118Checkpoint620.lean
lake env lean --trust=0 -DwarningAsError=true Audit/Cycle620I118.lean
lake env lean --trust=0 -DwarningAsError=true Audit/I118Closed620.lean
lake env lean --trust=0 -DwarningAsError=true Audit/I118ByteCorpus620.lean
```

The recorded rerun used direct `lean -j 1 --trust=0 -DwarningAsError=true -o …` for each new module and the same Lean executable and strict flags for audits. The last audit also reads the four actual byte files and runs finite executable regression checks. It is not part of the proof's trusted result.
