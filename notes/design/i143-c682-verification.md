# I-143 C682: verification and readback

- Integration pin: `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`. The standing (`0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`) and inbox (`60f0ce5dea7a0040eab89713a45510101e0c282c`) blobs matched the initial I-143 reads at the intermediate and terminal preflights. No STOP, rewrite of the frozen statement, or change of specification.
- Prior work pin: `47e1226fb404d35818ec2acf2feedab89adcbfb3`. The temporary object workspace had reset. Restored 284 exact source blobs (211 exactly in integration; 73 work-only with no override of an integration dependency). Reused 181 prior strict objects only after source/dependency pin checks; directly compiled the other 103 closure items, including the previous negative audit. Three further supporting modules were re-read and compiled at the prior work pin for the later audits.
- Lean 4.35.0 release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Focused direct commands used `lean -j 1 --trust=0 -DwarningAsError=true -o <object> <source>` for modules (with the verified import path), and the same options on the audit sources. An independent source/object workspace built the GitHub-readback sources, including a combined focused import of all 18 new Yulang modules. All 17 focused audit files passed; 127 axiom prints only used the allowed `propext`, `Classical.choice`, and `Quot.sound` set. [Full focused replay](i143-c682-replay.txt).
- Five actual positive certificates and the final exact-empty pending counterexample are kernel-checked, including its deferred status and residual model equivalence; coverage is checked against the independent declarative judgment. The 96/96 positive one-alternative counts and the 32/32 deferred controls are executable guards, not blanket proofs. A monolithic scratch attempt was killed, and optional kernel evaluation of the raw list length timed out; those were not counted. The chosen split kernel audits and independent replay completed. No whole Lake build, whole verification script, hosted CI, or Rust was run.
- All source and audit changes were appended to or added on `work/dots-main` only; no force update. The checked aggregate roots are append-only. No bytecode/cache artifacts were uploaded.

## Stage pointers

- Stage 1: `4a10834ce1d42dcd20508ea5633aa014c7f9d950`.
- Stage 2: `3a95ef67a184beff41565967c68560795b2a65c4`.
- Stage 3: `c08808643c28dc656f3c32059de2faf56d302fdc`.
- Stage 4: `f6170f3ed128a20f7dea360e1ceed72a3f0dedd0`.
- Stage 5: `10047a8c052837d7dd55f2f4b10f88db3e0e03db`.

- Stage 6: `9c8c2ff76846a3800e020572fe734723cdba81c0`.

## Content pins

- `f9716d130d2652dbe7779851a9fbbe204f52e879` `lean/Yulang/I143CovariantChannels682.lean`
- `decff39eff3b40035654d64cc3ac2951dfdb4980` `lean/Yulang/I143FieldChannels682.lean`
- `8043352f10449a8ea0e202a34a936233353c1370` `lean/Yulang/I143CaptureRestore682.lean`
- `cf39d5d2c50eef83919b7e9eb434af4d13e6337c` `lean/Yulang/I143NestedEnvelope682.lean`
- `7284fba5df9df756e834deeeae1423593fec57b7` `lean/Yulang/I143NestedRewrite682.lean`
- `32a0bdbc207f0b1daf5d5e5b949a021b9663b385` `lean/Yulang/I143NestedResume682.lean`
- `638b34503d19ca971a902ec8c76f0bd8923bfdcd` `lean/Yulang/I143NestedActual682.lean`
- `65045437522676d883137f5c9b42c5e75bcbbb07` `lean/Yulang/I143LatticeBoundary682.lean`
- `a09480aec00e87425aa59ea93457cdfcb57c5730` `lean/Audit/I143C682Nested.lean`
- `e9e24c34a3a9839193a7b5d59ed89e5bd2426723` `notes/design/i143-c682-covariant-channels.md`
- `e01b23663b599ec15dcec402f1bb5b577aad3ca8` `notes/design/i143-c682-field-channels.md`
- `ee5069636b80c2c71f354f99778b60b91c81f74d` `notes/design/i143-c682-lattice-boundary.md`
- `420d2ef469d658fc0289db77d5b2862650bf8888` `notes/design/i143-c682-main-strict.txt`
- `5fe71a31f70367d3e0070b1aa0d6c7865dd304f7` `lean/Yulang/I143FlatRecord682.lean`
- `6df6400596865035e51033b614dcac74ad0d095b` `lean/Yulang/I143FlatDefault682.lean`
- `c4153d15195fe7edf6951d9841307975610b51b0` `lean/Yulang/I143ModularEnvelope682.lean`
- `cc4970e7e552918e7572e5fc06724e92e0218341` `lean/Yulang/I143DefaultRewrite682.lean`
- `7bfab20a9518b6e4be37c675594ea857d58ae607` `lean/Yulang/I143DefaultResume682.lean`
- `e924c41210c1b5de8b28921c35e422d6164db447` `lean/Yulang/I143FixedTail682.lean`
- `edb81bb3b9d714a89a5d8fee8530ff9a3b9ad676` `lean/Audit/I143C682Modular.lean`
- `8f38eb76c202e978f89f9c80948c9bdf89dcd7bb` `lean/Audit/I143C682Default.lean`
- `004aef788a924a86c6c12f3020f5fe205b623a8b` `lean/Audit/I143C682Closed.lean`
- `43cccad55ef6da1b6994bcf6dc7ed910fdd7b1d8` `lean/Audit/I143C682Regression.lean`
- `ffeb5e324ff32dab4f5cbf8f88decb777e1c8fdb` `lean/Audit/I143C682Kernel.lean`
- `b86748466bc33492348c8a7493434652f58a177c` `lean/Audit/I143C682MixedKernel.lean`
- `b1de694c38cae9e0fcf5d4dbcccbea3c3abfb3d8` `lean/Audit/I143C682FieldKernel.lean`
- `0f0b830fe81cd9c907f59d635c04b966ece4f358` `lean/Audit/I143C682DefaultKernel.lean`
- `58faf92a4c98be083a00e2bdaa17391c7eb6e501` `lean/Audit/I143C682DefaultBoundaryKernel.lean`
- `85f9a90ae4edf970c413ff2757eaab102efdacdd` `notes/design/i143-c682-flat-record.md`
- `69b67e5cc84b1731dbcb96e9fd58199304f766bc` `notes/design/i143-c682-default-resume.md`
- `c1d5fb4860622fe1bb352c836c807ba7ada23944` `notes/design/i143-c682-fixed-tail.md`
- `5371f9a44f4e746aa6a04aee110c9298a1d19888` `notes/design/i143-c682-modular-strict.txt`
- `9bc40ca27a3af247733b05c18b559f2adc0c3d09` `notes/design/i143-c682-default-strict.txt`
- `b3b4ff90153d56097d19e879194f6f6024d15409` `notes/design/i143-c682-closed-strict.txt`
- `8660ebd08d012b94ea25d2e535b79230e880e330` `notes/design/i143-c682-regression-strict.txt`
- `9675ef1fea7486adfefccdfbb25dc01b56b759e8` `notes/design/i143-c682-Kernel-strict.txt`
- `c53d43302be2691d1e2a9782c9d7308e615c8171` `notes/design/i143-c682-MixedKernel-strict.txt`
- `bd0411a947612c18a869fff2cf0ca58b7a181cdf` `notes/design/i143-c682-FieldKernel-strict.txt`
- `e500aa7316546e92629ab5f2be845e3b876782db` `notes/design/i143-c682-DefaultKernel-strict.txt`
- `cb789c8ea0b0b8e75fdc1013080e89ede5db9410` `notes/design/i143-c682-DefaultBoundaryKernel-strict.txt`
- `8cd2d0061a1191bdb3730883eae3bc34b03fa1e9` `lean/Audit/I143C682RawKernel.lean`
- `5d1b3c05b0b389a7ccd640fa95a2fe394584bacd` `notes/design/i143-c682-RawKernel-strict.txt`
- `5d81d1147532d3bbb9613e054c10a9773b470e80` `lean/Yulang/I143UniformEnvelope682.lean`
- `e8ff88ec2eafe702ade690b58706d04bd7e80989` `lean/Audit/I143C682Uniform.lean`
- `96c375088b78945521759e89d74a193e5f93e0f2` `notes/design/i143-c682-uniform-strict.txt`
- `c48d453f0ca1587fa12efa2358e1e58e7acd9274` `lean/Yulang/I143EnvelopeReindex682.lean`
- `fab2e7df48fe75757bbdd949cc3a5c37db64de80` `lean/Yulang/I143DefaultControls682.lean`
- `de80d47616f65b29532ae60295c4799a16346957` `lean/Audit/I143C682Reindex.lean`
- `3ea7659018b16617c2bcbc76d49dc04c30190df7` `lean/Audit/I143C682DefaultControls.lean`
- `5d8d88b8e8d045a74840ccf4f600ec9a23911f17` `notes/design/i143-c682-reindex-strict.txt`
- `2209f4eed44e9d1596c36f1508cd5dd3b87f2f09` `notes/design/i143-c682-default-controls-strict.txt`
- `70348c651f8c351b45ff95d979b85807b68ab552` `notes/design/i143-c682-default-controls.md`
- `ad14592b2c70101eb46e831e6f74d5b36784fd65` `notes/design/i143-c682-next.md`
- `0e7ed74aaa6f1894d0ab4ee8a28d5745f9b8f145` `lean/Audit/I143C682Atlas.lean`
- `ae565fd2f815632e4ace85054ed9ad0a19179d78` `notes/design/i143-c682-atlas-strict.txt`
- `1cb2659ac370d6c564c9cf31fd5206b4b2d3accc` `lean/Yulang/I143EnvelopeProducts682.lean`
- `d3401740f3b42012b15ba35b5319289c365bf79b` `lean/Audit/I143C682ProductDefault.lean`
- `5996de8486187aaeb0b5c0f42b532d379ce67d1d` `notes/design/i143-c682-product-default-strict.txt`
- `7fbcb2d77d902d547c9e1e9207b2e2a8481ccd7a` `lean/Yulang.lean`
- `ea5a05d82198f861b1eb907e89e74f84eaf3859f` `lean/Audit.lean`
- `f2a267d4dc2370ef7199024c888ae540befe926f` `lean/README.md`
- `e0c76cc8389b6fad9c95b446193c7ee3981065e1` `lean/Audit/I143C682Outcome.lean`
- `90c1f1128c90e97f79985e861facc8d33a6afba6` `notes/design/i143-c682-outcome-strict.txt`
