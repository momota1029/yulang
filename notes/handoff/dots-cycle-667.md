# Yulang dots C667：引用・原本の物理窓・回復を分けて照合

開始 2026-12-06T06:25:58.616Z、報告固定 2026-12-06T07:16:19.518Z（50.35 分）。統合 5000431825d0f1bb0aac32d4f765054f8a57eaa2、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、inbox e71ce35adfc49da94e4ee878afe78d43a328586c。全面 STOP なし。前周終了 22a38a81effd00e0b07b888e8204453e84932367。新規再現パケット 110 パス。利用量枠は不明。

## I-137：固定前の独立な局所照合

- ASCII 引用符の最大連続幅は native UTF-8 とスカラーで一致。通常文字列は閉じに一つ消費、heredoc は最大連続幅が一致する場合だけ閉じる。長すぎる run の後半を閉じにしない。opaque 回復と意味側の escape は別で、通常モードの孤立した閉じ引用符を意味側は残し、もう一つの引用符が直後にあれば一つを内容に含める。
- Unicode escape を ASCII hex・誤り・所有する閉じ波括弧・未消費入力に分解。即時 EOF の二つの Missing は同じ位置でも別。誤り幅は正の UTF-8 幅。途中モデルが誤った quote run の内部を閉じと誤認したため固定 Rust ソースを読み直し、最大 run を一度に読む処理に訂正した。無フェンス文字列のモデルは空の補間子に限り局所で進み、非空の補間コードは明示的に渡す。
- 固定 quoted-punctuation 原本では、手入力の opener がなくても保守的な code 状態から引用範囲 [1173,1186) を選べる。`first_mask_owns_exact_global_bytes` は任意の成功 mask が同じ原本上の正確な native byte slice を所有することを示す。生バイトの `).` 候補 1178 と 1187 のうち前者だけを取除く。後者による物理窓は受け手 [1157,1188)、field [1188,1195)、引数 [1196,1211)。本番構文木の出現を意味しない。
- `incoming_written_exact` は任意の原本で最後の物理行より前の UTF-8 を往復照合し、既存の限定レキサが root 状態で LF に達することを要求。open-block-comment は今回の実バイトモデルで拒否。reserved-argument と extra-space は前置列を通り、物理3窓があり、物理範囲のみでは区別できない。先行C651監査が報告した 1192/1196 のどちらかの零幅 Missing が供給されれば、同じ窓との干渉のため拒否する。
- `check_agreement_exact` は任意の元パス・原本・候補・供給された観測に対し、同じ原本から算出した窓、同じ3範囲、干渉のない既知の回復射影を要求する。Rust 観測を真正な同一 parse から得ることは別の義務。余分な空白をもつ実例の新しい Rust 陽性結果は未取得。
- `auto_plan_exact` は原本の保守的な LF 前置列、引用なし又は完了した通常文字列が一つ、原本窓にある固定目印がそれぞれ一つ、および3範囲の関係。同じ限定断片では手入力の mask・opener/mark・末尾行窓は不要。複数引用、未確認 opener 等は対象外。生候補の成功を実診断や packet 受理としない。
- 合成した verify_source_exact は、原本から得た候補を同じ原本について供給された観測と照合する。元入力だけから実パーサーを再現する定理ではない。
- 行頭の ASCII my と横空白を独立な条件に足すと、物理候補だけなら残る行コメントを原本で退け、no-call は形を返さない。extra-space は物理候補を保ち、reserved-argument も形としては通るため依然として実構文回復が必要。

### 固定原本の境界（新しい実 Rust 結果ではない）

| 原本 | 今回の局所モデル | 追加で要る観測 |
| --- | --- | --- |
| quoted-punctuation | 引用の偽 `).` を除外し、後続の正確な3窓のみ | 同じ本番 CST の owner と回復 |
| extra-space | 物理窓 [1158,1181) / [1181,1188) / [1189,1203) を保持 | 同じ parse の陽性と診断・提出の両入口 |
| open-block-comment | 前行から閉じない保守的 lexer 状態で拒否 | 本番のコメント所有を同じ parse から確認 |
| reserved-argument | 前置列と物理窓は通る。C651既報の1192/1196の一方だけでも照合を拒否 | その回復を今回の同じ parse から取得 |
| line-comment / no-call | 前者は物理行頭、後者は物理範囲の条件で除外 | 既存対照を同一の本番観測で再走 |

## I-134：既存の有限行核の準備のみ

- Operation を family 表示へ落とすと型引数・barrier は残るが、同じ family の別 operation は区別できない。相手行の同じ完全項目について operation も一致する条件なら行包含を反映する。粗視化で過剰に捕捉される個数と、残余の過小評価を既存 Effects 上で確認。handler のソース対応や選出規則を増やさず、I-134 は未固定・未計数。

## 検証と残り

- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)、-j 1 / trust=0 / warningAsError。下記の focused replay を公開 blob から取得し直し、ログはバイト一致。新規の宣言照会 148 件と実行対照 190 件（内包再走を二重計上せず）、標準公理のみ。全 Lake、root Audit、tools/verify-lean.sh は未実行。
- 固定した実 Rust 比較器は source/ref/lock と fixture 検査を通ったが Cargo is not installed で exit 127。新規 Rust 実行、同一 immutable parse の owner・range・recovery は未取得。I-137/I-134 最終命題は未固定。原本・旧凍結／Lean core／Rust／spec／CI を変更していない。
- 既存の [同一 parse 比較依頼](../questions/2026-12-06-i137-c662-parser-observation.md) はそのまま。新規質問ノートなし。次は同じ Rust 観測を取得し、extra-space の陽性と2陰性を同じ root の3範囲と回復で検査し、診断/提出の両入口に接続する。今回の限定負例で旧凍結命題を否定したわけではない。

### 各公開再現のコマンドとログ（SHA-256）

- P1: [replay-quote-width.sh](https://github.com/momota1029/yulang/blob/d8ce64781e62474c13772414d96494dfdf430366/notes/design/i137-c667/replay-quote-width.sh) · [出力](https://github.com/momota1029/yulang/blob/d8ce64781e62474c13772414d96494dfdf430366/notes/handoff/dots-cycle-667-quote-width-replay.txt) · f6c88dbce2ed22ee0bd7aa8f1f89672e00e3c47dcac1c62ad608aa374c1146e6
- P2: [replay-opaque-string.sh](https://github.com/momota1029/yulang/blob/d266409a7be5dd4a8ce723eb5fc19c2f012f0594/notes/design/i137-c667/replay-opaque-string.sh) · [出力](https://github.com/momota1029/yulang/blob/d266409a7be5dd4a8ce723eb5fc19c2f012f0594/notes/handoff/dots-cycle-667-opaque-string-replay.txt) · 6e85bbdf3ac13668738a53a6ad17cf9a7790ccac2c5347d478721c50f62fadfb
- P3: [replay-escape-owner.sh](https://github.com/momota1029/yulang/blob/f2e90d1b6a341472aa8ebe8c29b85505431b7e4e/notes/design/i137-c667/replay-escape-owner.sh) · [出力](https://github.com/momota1029/yulang/blob/f2e90d1b6a341472aa8ebe8c29b85505431b7e4e/notes/handoff/dots-cycle-667-escape-owner-replay.txt) · ed4e486ece9c63e74fd5baff49b56d60cf376bee1e9793f4d1cf0cc24749e1a3
- P4: [replay-unicode-escape.sh](https://github.com/momota1029/yulang/blob/c1a410b2651d36b3335c6c8e3953a9dfd39420f8/notes/design/i137-c667/replay-unicode-escape.sh) · [出力](https://github.com/momota1029/yulang/blob/c1a410b2651d36b3335c6c8e3953a9dfd39420f8/notes/handoff/dots-cycle-667-unicode-escape-replay.txt) · 402ab1590615350a43ed5f865a4ad25fde0fae336224eac80b15b55c8c9e63ea
- P5: [replay-unicode-bytes.sh](https://github.com/momota1029/yulang/blob/d4dfe751ec17af3baa972d4f1c82deda4c04e941/notes/design/i137-c667/replay-unicode-bytes.sh) · [出力](https://github.com/momota1029/yulang/blob/d4dfe751ec17af3baa972d4f1c82deda4c04e941/notes/handoff/dots-cycle-667-unicode-bytes-replay.txt) · fb023ab001662c26c1f751e1b26faa76bd0f27acd81173d7534fae1f0580edc8
- P6: [replay-format-owner.sh](https://github.com/momota1029/yulang/blob/0461a6b188e87bccdfe59a522660c41c53e5535b/notes/design/i137-c667/replay-format-owner.sh) · [出力](https://github.com/momota1029/yulang/blob/0461a6b188e87bccdfe59a522660c41c53e5535b/notes/handoff/dots-cycle-667-format-owner-replay.txt) · 18b1480c15b91b59f1d2fc588d32029bea5e3fbe238198f636a5a7455e5305c6
- P7: [replay-literal-step.sh](https://github.com/momota1029/yulang/blob/df7e959206c35e33c02e80c7ce41d13369b4b5e4/notes/design/i137-c667/replay-literal-step.sh) · [出力](https://github.com/momota1029/yulang/blob/df7e959206c35e33c02e80c7ce41d13369b4b5e4/notes/handoff/dots-cycle-667-literal-step-replay.txt) · f041a684d0fb10855eec4586d56dabb276b7e72f275c97cc1c1bf6d1780553c5
- P8: [replay-literal-run.sh](https://github.com/momota1029/yulang/blob/0db46ea429b147d984a67810e25b97711baa7209/notes/design/i137-c667/replay-literal-run.sh) · [出力](https://github.com/momota1029/yulang/blob/0db46ea429b147d984a67810e25b97711baa7209/notes/handoff/dots-cycle-667-literal-run-replay.txt) · 593b46764c1540592cae530febc1041d68ca26888f1eca413a7d25abc4e0e755
- P9: [replay-literal-open.sh](https://github.com/momota1029/yulang/blob/00d1ac59002fd878000826f5c6daff5a10934ec7/notes/design/i137-c667/replay-literal-open.sh) · [出力](https://github.com/momota1029/yulang/blob/00d1ac59002fd878000826f5c6daff5a10934ec7/notes/handoff/dots-cycle-667-literal-open-replay.txt) · 3602f6c7f938dab153c546630531118e3a710a97728bd4e61ed4d5f7002b7fdc
- P10: [replay-masked-delimiter.sh](https://github.com/momota1029/yulang/blob/ebce5a3acb7de19db0aac248c27aba0b08100773/notes/design/i137-c667/replay-masked-delimiter.sh) · [出力](https://github.com/momota1029/yulang/blob/ebce5a3acb7de19db0aac248c27aba0b08100773/notes/handoff/dots-cycle-667-masked-delimiter-replay.txt) · f1d53908215fc129cb4b04712a1152768358ff4834dc9116d28b37703b7c72d6
- P11: [replay-mask-set.sh](https://github.com/momota1029/yulang/blob/4a596c9cf09483d618c397a74c9fbb3800ff8749/notes/design/i137-c667/replay-mask-set.sh) · [出力](https://github.com/momota1029/yulang/blob/4a596c9cf09483d618c397a74c9fbb3800ff8749/notes/handoff/dots-cycle-667-mask-set-replay.txt) · 1f0cceea0f0c1ead0a18e9ba0ff2b61303fe7ef63b463d1b665da3bf284bef36
- P12: [replay-candidate-windows.sh](https://github.com/momota1029/yulang/blob/af7e43603540d0ba5bc84199d49524a4e51225e4/notes/design/i137-c667/replay-candidate-windows.sh) · [出力](https://github.com/momota1029/yulang/blob/af7e43603540d0ba5bc84199d49524a4e51225e4/notes/handoff/dots-cycle-667-candidate-windows-replay.txt) · 238e8805d41bfce6aa38cd327ce621ec5a925a12118f017477e1943f1b470870
- P13: [replay-candidate-agreement.sh](https://github.com/momota1029/yulang/blob/624c551dba2070a6a374c73015fbf4d9a4417cf5/notes/design/i137-c667/replay-candidate-agreement.sh) · [出力](https://github.com/momota1029/yulang/blob/624c551dba2070a6a374c73015fbf4d9a4417cf5/notes/handoff/dots-cycle-667-candidate-agreement-replay.txt) · 7727bfcea13efaa933ac0cb1b0e725e384182fbe345e6e56c45cc7af5d117644
- P14: [replay-operation-projection.sh](https://github.com/momota1029/yulang/blob/911c500dd9737242519f2765b47fb27a39c63f2d/notes/design/i134-c667/replay-operation-projection.sh) · [出力](https://github.com/momota1029/yulang/blob/911c500dd9737242519f2765b47fb27a39c63f2d/notes/handoff/dots-cycle-667-operation-projection-replay.txt) · 977848159659eaa626daf4c377e0abaec2ada3c54c8d89a26e59a58f72237de5
- P15: [replay-operation-coverage.sh](https://github.com/momota1029/yulang/blob/56c3fd93ef063c01177dae3fef7e5014d243e4e9/notes/design/i134-c667/replay-operation-coverage.sh) · [出力](https://github.com/momota1029/yulang/blob/56c3fd93ef063c01177dae3fef7e5014d243e4e9/notes/handoff/dots-cycle-667-operation-coverage-replay.txt) · 60f1ba0ac3fc528442be3913a71740ec6c2d42fc3c385852cf41043c01a2e9cb
- P16: [replay-incoming-scope.sh](https://github.com/momota1029/yulang/blob/81ab4f3922b5ed744dcfc8f37a6bb0e69a0d9532/notes/design/i137-c667/replay-incoming-scope.sh) · [出力](https://github.com/momota1029/yulang/blob/81ab4f3922b5ed744dcfc8f37a6bb0e69a0d9532/notes/handoff/dots-cycle-667-incoming-scope-replay.txt) · a22b2bf972bcb8ff0a65a40eb559de6b740386eacf5a8e5debddc9ba5d44b67a
- P17: [replay-recovery-reject.sh](https://github.com/momota1029/yulang/blob/3aae162a7f976908f1a41a0999466ccfff6bd68f/notes/design/i137-c667/replay-recovery-reject.sh) · [出力](https://github.com/momota1029/yulang/blob/3aae162a7f976908f1a41a0999466ccfff6bd68f/notes/handoff/dots-cycle-667-recovery-reject-replay.txt) · a671c49dd6f740e96856eb0b7deae1cd906698eba67dde7529a994d92b1198cf
- P18: [replay-selected-literal.sh](https://github.com/momota1029/yulang/blob/1c8aa5f776f4b1bf4741e2b7d58dce3363347991/notes/design/i137-c667/replay-selected-literal.sh) · [出力](https://github.com/momota1029/yulang/blob/1c8aa5f776f4b1bf4741e2b7d58dce3363347991/notes/handoff/dots-cycle-667-selected-literal-replay.txt) · a10028b789db00e5b39bb7f81a3e3219d67a73838651eda277996408bdadcf14
- P19: [replay-automatic-masks.sh](https://github.com/momota1029/yulang/blob/bfd3a745004b9aaea42b99a3416d950c455b0b47/notes/design/i137-c667/replay-automatic-masks.sh) · [出力](https://github.com/momota1029/yulang/blob/bfd3a745004b9aaea42b99a3416d950c455b0b47/notes/handoff/dots-cycle-667-automatic-masks-replay.txt) · 86fe9f74ebbd252f0b8f932263ac16baef0810e4e455653c060de4b387891802
- P20: [replay-auto-windows.sh](https://github.com/momota1029/yulang/blob/7a545db0ae1138bd46372ab1ac637f2de7f69f5e/notes/design/i137-c667/replay-auto-windows.sh) · [出力](https://github.com/momota1029/yulang/blob/7a545db0ae1138bd46372ab1ac637f2de7f69f5e/notes/handoff/dots-cycle-667-auto-windows-replay.txt) · 1c09c648535c31da015d7d66db6e79af07bc58ca9ac819074e9b264b58c4dafb
- P21: [replay-source-agreement.sh](https://github.com/momota1029/yulang/blob/8445a3336a97cb65d833d6a2dd2748a20002f750/notes/design/i137-c667/replay-source-agreement.sh) · [出力](https://github.com/momota1029/yulang/blob/8445a3336a97cb65d833d6a2dd2748a20002f750/notes/handoff/dots-cycle-667-source-agreement-replay.txt) · 01f68cbf193590699bfbbe4e6a0bb815ce1661badc711e80abf55b8ae2790e7b
- P22: [replay-binding-head.sh](https://github.com/momota1029/yulang/blob/ab4e2034ef992141edad0e5164cb796bab43551f/notes/design/i137-c667/replay-binding-head.sh) · [出力](https://github.com/momota1029/yulang/blob/ab4e2034ef992141edad0e5164cb796bab43551f/notes/handoff/dots-cycle-667-binding-head-replay.txt) · a32d26f5e5440634dd3b6d661a767dc8bad3083ec4901a9bb5f82cd31820f9f0
