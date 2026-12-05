# C657: 通常呼出しの原本対照と、上段から role へ進む境界

- 統合基準: `1258475ea30ce155b49846f96b4a588a854902c7`。standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `d29455b7cfb46f7da72760f718b66f3c3a536bd4` を再取得し、全面 STOP なし。直前の終報 `198d2c35104f895ea2d72029d0c22b15c9845d91` から続行。成果は `work/dots-main` のみに掲載した。

## 通常呼出しと、実原本で成り立つこと

- `authored_negative_final657`（具体例への健全性・完全性の適用）: 同じ 567 バイトの entry に対し、47 バイトの `my impl` は読み込まれて検査されるが可視候補ではなく、最終結果は候補なし。97 バイトの子で `our impl` と `pub impl` を両順に並べた場合は、どちらも異なる原本窓の二候補が残って曖昧。三例とも先行生成の原本証拠を返し、辞書を返さない。いずれも「入力全体を読めなかった」という結果ではない。
- `original_nonselected_ordinary_lifts657`（補助）: 任意の元ファイル・出現について、書かれた通常側の前段と型付き選出関係があり、決定がどの head も選ばないなら、先行 release の証拠付きの最終結果が返り、辞書はない。 `hidden_rows_no_match657` は検査対象の loaded rows の数を制限せず visible projection が空なら、root inspection がない場合に候補なし。 `two_capturing_rows_ambiguous657` は where 入力のない二つの非検査 capture の順を逆にしても曖昧。
- `pure_ingress_uses_same_header`（具体例の入力）: callback を `E::o()` から `true` に替えた 565 バイトの元 entry で空行になり、48 バイトの子と head は同一。後続の entry の窓は 2 バイトずれる。注釈から効果を捏造していない。

## 上段からの fallback

- `marked_upper_missing_field_no_final657` と `marked_final_is_upper657`（旧入口の完全性の境界）: 現行の読取器は上段構文が見えた時点で、その枝に留まる。静的診断がなく、元の literal record に要求された field 名がなければ、role 側の「候補なし」ではなく結果を返さない。上段構文で旧入口に成功がある場合も実際に上段の証拠を持つ。
- `actual_fallback_gap657`（実原本）: .yu 二ファイルで、`w` はあるが要求 `v` はなく、静的検査は無故障、可視な `V ({w: 'a}) (A 'r)` は元ファイルにあり、引数は実際に効果 `E` を含む。旧入口は結果を返さない。これは §6.4 が定める探索順に対する**既知の実装範囲の差**で、Yulang 一般の拒否規則の追加ではない。
- `opaque_election_exact657` と `opaque_result_agrees_with_every_payload657`（照合の両方向・補助）: 任意の有限 head 列について、レコード自身または該当フィールドを変数に捕捉するか、payload を読む前に不一致になる範囲だけを扱う。順序付き独立関係に一致する。そこで返る決定は、任意の payload に対する相応の普通の選出に一致する。payload の型を主張したり、仮の値型を入力したりしない。payload を読む head や where は範囲外として区別する。

- `authored_pure_ready657`（具体例の最終適用）: 純粋版も元と同じ head と同じ子の literal を選び、空行・移動した元窓・先行 release・ready 辞書を返す。
- 指定した元原本では行の共変な一方向の包含が狭義になる割当てがある。`authored_mutated_receipts_rejected657` は、実原本の報告を一方向の辺の省略、辺の両端反転、kind 変更、極性変更のいずれかで差し替えると拒否する。空行版と効果版を互いに差し替えることもできない。非公開行は原本由来の行報告そのものを持てるが、選出は別判定。
- `closed_literal_fallback_exact657`（限定原本関係の健全性・完全性）: 任意の元ファイルと出現から、該当 field のない literal record、無故障静的範囲、実際の行引数、空 where の全 loaded rows の物理同定を読み直し、許される非検査の head のみを可視射影から選ぶ。実ファイルでは同じ出現で旧入口が結果なしでも、別の限定分類器が実際の可視 head を返す。旧入口を変更せず、別の和型では旧成功をそのまま保存し、新しい欄を消せば旧失敗を含めて結果全体が元に戻る。
- `original_extended_fallback_written657`（実原本、前提なし）: この限定版は元の可視 head と、それを選んだ後の `h.yu` の実際のメソッド名窓 [39,40)、literal 本文窓 [45,47) まで返す。これは literal の元位置であって、従来の全辞書・release・実配線ではない。

## 公開と検証

UTC 2026-12-05T20:32:22.704Z 開始、2026-12-05T21:23:01.883Z に検証を締めた（50分経過）。途中心拍を除く公開差分 72 パス。

- 通常の非選出・子原本の入口: `7460ebd0c2e099546a09f21d28e024eb6738ae39`
- 静的名簿・純粋原本のバイト・通常の実行対照: `be127aa6d7db39878471e6cb941cf3eda9fdd4d7`
- 上段の境界・純粋入力・物理候補: `5f6ac6ea4a0ed64c8cdfdcbdae5b8d50dfa2e827`
- 通常側の原本名簿・先行生成・不透明 payload: `51ac2b90e64ebc3b1163dc6a6804f5f4695dae5c`
- 非公開と曖昧両順の最終適用: `8eb975e7fe7e0565f62ff8d4437253c4027237bb`
- 純粋側の静的検査と小さな上段対照: `60e3917f4d9e382e6ea02be88f7ded9341465936`
- 実ファイルでの上段の穴と不透明選出の同値: `0789ed66fffcb346351d2341a61e67efc8a054bd`
- 通常の空行選出と限定 fallback の実行・独立同値: `b4f6509e43526f6d18a54574387f320ae29f3827`
- 純粋な元原本の最終辞書と実ファイルの fallback 適用: `3e1a8667bc3ff884f737dd3753cbcd51fcda2260`
- 元の literal 読みと旧成功を保存する別 wrapper: `7898d73568ac0c47643136720136ad96fc35fd4d`
- 元の行制約の改変拒否と不透明条件を外せない反例: `3839e71f0ad05d837271ba1d554cf2dad1ce9bc9`
- 原本報告の交差拒否と旧入口の完全な回収: `0a5441919cb647857bd4d4b11719ca756ce7d68e`
- 実原本からメソッド本文を持つ別 wrapper への適用: `22e069a0ebf495a63d6207dc2d6778bed27fa34b`
- 元ファイルの独立バイト検査: `997b00b5fd6ca1acce5dc64aa81e46fe75b492c3`

公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。対象の追加ライブラリ2モジュール、通常・新 fallback の限定証明は標準公理 `propext`、`Classical.choice`、`Quot.sound` のみ（公理なしのものも含む）。既存の C654 62、C640 12、C645 20、C656 10 の回帰合計104件を今回再実行し PASS。 [75宣言の公理監査](dots-cycle-657-axioms.txt) も付けた。新しい元ファイル実行対照12件も PASS。初回の旧対照では fixture の作業位置が不一致だったため、正規の元ファイルの場所で再実行した。
公開元データから非公開・曖昧の最終証明と通常側の対照を再監査した。純粋側の最終辞書も公開版で再監査した。旧入口を消去で回収する証明と、原本報告の改変対照も公開版で再監査した。実原本での限定 fallback と本文・互換性も公開版で再監査した。公開版全段を一度に作り直す試行はメモリによる中断があり、通過とは数えていない。[独立バイト照合](../design/i134-c657/fixture-audit.txt) では8ファイルのハッシュと証拠の窓を別に確認した。
[変更差分ゲート全文](dots-cycle-657-verify-lean-no-build.txt) は終了 0（`verify-lean.sh --no-build`、C656 の再現済み公開 Lean 入力から）。ローカルパスだけを伏せ字にした。全 Lake、Rust、Yulang2 実機は未実施。[Yulang2 の一次監査との対照](../design/i134-c657/y2-comparison.md) は、既知 receiver の field が見つかる対照と古い候補数を読み、今回の新しい原本を旧実機で試したとはしない。

## 限界と次

**I-134 は未固定。** payload の constructor を読む head や、capture を where が使う場合には、普通の照合と K2 が payload で変わる実際の反例がある。限定版を拡張するときは、この二つを無かったことにしない。次は (1) 実際の先行生成と元の型／本文窓を fallback と一緒に持つ、(2) 一般の companion なしの証拠と where が値を検査できる境界を独立に記述、(3) 断片を固定する前に [guard 一覧](../design/i134-c657/guard-review.md) の各判定と元の関係を突き合わせる。I-136 の子 role や裸 impl、Rust、統合枝は変更なし。質問ノートなし。使用量の枠は不明。
