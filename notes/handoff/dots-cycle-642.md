# C642 / I-128 を受領し、I-125 の固定前に二つの意味を切り分けた

開始 2026-12-05T01:33:34.264Z、終了記録 2026-12-05T01:40:24.195Z（6.83 分）。前回 C641 の対応報告と completed 心拍あり。復旧なし。I-125 の新しい固定 Prop はまだ公開していない。I-128 §1 が定める「固定を行う周」が第1周なので、期限の周はまだ計上しない。

## 根拠と範囲

- 最新 `integration/m1-final` は `32433718b3c3ac7038efabb419f4c21ede8b300e`。I-128 が C640 の独立監査を受け取ったことを、I-126 C635 と I-127 C640 の二つの監査、C640 報告と括りの在庫と合わせて確認した。I-127 の待ちは解除。旧 B と旧反証を変更せず、土台は `ScopedWrittenAndPhysicalI127640` のまま。
- [固定前の guard 在庫](../design/i125-c642/guard-inventory.md) に書いたとおり、今回の公開物は分離した観測と補助命題。既知の上段以外で、同名 role の候補単位と role 間の曖昧/K2 の相対順を決めない。未知 receiver の規則、旧 pooled scan や後続の出力で代用しない。
- [判断を待つ質問ノート](../questions/2026-12-05-c642-i125-known-method-role-priority.md) を公開し、具体例を二つ、遅延案を先頭にして本人に案内。前者では名前二つ／適格 role 一つ、後者では別々の二役割に二つの適格 head があり、`Visit` だけが位置0の子で K2。受け手そのものの root K2 は無い。これは一つの role の goal 内で K2 が先という確定済みの規則を聞き直すものではない。

## 検証できた独立部分

- `role_seat_exact642`: 任意の元の二位置と、任意の role row・decl row について、実 tape に当該 role row と宣言行を持つ二位置適格 seat があることと、同じ行に独立な `MultiHeadWritten` と両方の `WrittenVisit` 非 miss があることは同値。report の勝者や既知の適合モデルは前提にしない。
- `role_head_return_exact642`: 任意の同じ入力・行について、その実 tape seat に位置からの帰りがあることと、当該 role/宣言行の書面 seat および `PairInspectsCycle` は同値。別 role の帰りを借りない。where の子の新しい役割別定理や、複数 role 間でどちらを報告するかは主張しない。
- `one_match_gap`, `separate_role_cycle`, `same_cycle_reordered`, `both_safe_contrast` が各 authored site の対照。独立に書いた4 UTF-8 ファイルを読み込み、依存を変えずに `decodeTrial`、`run635`、`check635` を再生して、同じ role row の事実と全バイト一致を実行確認した。改変対照は宣言順反転、両役割安全、間違った呼出し出現、別ファイルから借りた report/wire、偽の role 出典。C635 の pooled 診断を観察しただけで、I-125 の仕様としない。
- Lean 4.35.0 `-j 1 --trust=0 -DwarningAsError=true`。全バイトの decoder を核の `decide` だけで直接正規化する試みは 150 秒で終了 124。成果として数えない。最終は kernel が authored positions の補題を検査し、独立な実 UTF-8 バイトを実行で照合する分割。7件の公理照会は `propext`, `Classical.choice`, `Quot.sound` の範囲、15件の新規実行対照は終了0。C640の12件・C635の43件も既存公開ログと byte-for-byte 一致。全体 `lake build` と `verify-lean.sh` は実施しない。使用量枠は不明。
- 公開は `work/dots-main` のみ。補助の先端 `a5f70052f3c03fadd71381bf51ba629f81d94d04` の新規11パスを読み戻し、後置の帰り補題を含め別出力先から再ビルドし、最新の7公理照会と15対照が一致。凍結・spec・計画・集約・Rust は変更しない。

次は返事を確認する。返事未着でも、その判断に依存しない field/companion の原本からの出典復元と上段での下段スキップの設計は進められる。ただし、意味が決まるまでは全域の I-125 Prop は固定せず、期限を進めない。他の課題には広げない。
