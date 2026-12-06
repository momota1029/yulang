# Yulang dots C669：元の引数・字句状態と旧窓読みを照合

開始 2026-12-06T08:25:51.664Z、報告固定 2026-12-06T09:16:04.318Z（50.21 分）。統合 `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c`、前周終了 `c1b0fae49c157e80c7260a5883cb5bea40f988ce`。I-137 最終命題は固定しない。使用量の枠は不明。

## I-137：どこを直し、どこが残ったか

- 元 UTF-8 バイト列から、コメント・引用の外にある末尾 `my` の名前／等号、受け手／フィールド／引数の三つの範囲を得る。限定した通常 ASCII の語・一段の `::`・一語または二語適用・単一フィールド record・従来の `[callee name]` を実際の範囲から読み、唯一の適切な形に結び付けた。通常横空白は残し、閉じた引用 `"場 ). 🌸"` の内側を三範囲と取り違えない。選出・候補・配線は構文判定の条件ではない。
- 対象は限定した字句範囲。たとえば現在の [固定 Rust 字句テスト](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/tests/lexical.rs#L2011-L2019) は NUD の `if?` を識別子として扱うが、今回の通常オペランドの ASCII 単語 reader はこの接尾辞形を対象にしない。この範囲外を文法エラーとは呼ばない。
- `full_call_exact` はすべての元バイト列とモデル結果について独立な `FullWritten` と同値。`check_full_call_exact` はさらに供給された既知の回復と、一つの同じ束縛 owner に属す構文木の一致を要する。実際の木が無い・射影が不明・別の元バイトや木を流用した場合には通さない。Rust の木がこのモデルを過不足なく満たすことを証明したわけではない。
- `full_submission_diagnostic_exact` と `full_normal_submission_unchanged` はモデル内の二つの実行入口で、元の静的 packet の順序・多重度を保存し、解決済み結果には新しい出現条件を課さない。`diagnosed_success_exact` は不受理内訳を追加しても受理集合が変わらないことを示す。元の綴りがモデルの対象外なのか、綴りは確認できたが同じ構文木の取得が不明なのかを区別した。これは利用者に返す言語診断ではない。
- 末尾の同じ本文を、LF 境界で前置し、旧・新とも前方字句状態が許されるとき、任意の前置バイト長で `full_raw_call_commutes` が結果（失敗を含む）と三範囲の移動を示す。`byte_insertion_never_authorizes_using_old_native_snapshot` により空でない追加では旧 snapshot の使い回しを拒否する。元 bytes にある `雪` で +3、未終了コメントを開く変更では判定が崩れる対照を確認した。見える imported operator table や CST root ordinal の不変性は主張しない。

- `combined_select_and_recover` は、先頭に追加した root children に対象印がない場合、移動する raw child index は全 child 数、direct-root ordinal は node 数であることを分ける。回復リストも新しい prefix 側と移動した suffix 側を同じ木から取得した、という明示条件があれば、既知の双方を検査する元の不受理・受理に分解できる。横隣の正幅エラーとは異なり、左境界の長さ0の回復は foreign owner でも拒否。元パーサーの木や回復が実際に分解できることは前提であり未検証。

- `no_isolated_terminal_reader` は、元ファイルの末尾スライスだけを見る任意の判定器ではこの限定モデルにすら一致しないことを示す。対象スライスが完全同一でも、その前で `/*` を開けば判定が逆になる。`no_terminal_window_reader_even_with_extents` は、**ファイル長・窓の絶対座標・窓の内容が全部同じ**でも判定は逆にできることを示す。固定した監査原本の対照でもスライス同一を再確認。さらに既存のコメント原本と、通常原本の前行末尾に空白3字だけ足した対照は両方1206バイト、末尾窓 [1148,1205) も完全一致するが、新モデルだけ両者を区別する（追加の手元再現、表の対照件数には含めない）。

## C651 の旧窓の誤受理を再現

C651 固定 `e6bdab26ea1c7767eaadc4b89bbf67018ae19705` の全 blob 6 個から、`readOccurrence`・`readsConsumerLine`・`readCallLine`・`parseArg` と各補助定義を行単位で取り出し、名前空間だけ分けた再現を検証した。測った末尾バイト窓を供給した。元の名前空間配置を保つ別の切り出しでも7対照の出力は完全に一致した。全 C650/C651 スキャンや packet の二入口を再ビルドした検証ではない。

| 元ファイル | 旧窓 reader | 新しい限定 raw モデル |
| --- | --- | --- |
| `entry.yu` [1145,1202) | 受理 | 受理 |
| `extra-space.yu` [1145,1203) | 拒否 | 受理 |
| `reserved-argument.yu` [1145,1197) | 受理 | 拒否 |
| `open-block-comment.yu` [1148,1205) | 受理 | 拒否 |
| `field-if-with-reserved-argument.yu` [1145,1193) | 受理 | 拒否 |
| `line-comment.yu` [1145,1205) / `utf8-prefix.yu` [1148,1205) | 拒否 / 受理 | 拒否 / 受理 |

`old_check_is_blind_to_bytes_outside_supplied_window` は両方の窓が有効で選んだ bytes が同じなら、窓外が何であれ旧 reader の結果は同じことを示す。`old_exact_name_reader_accepts_contextual_pair` で `if else` が旧実装では通常の二語になったことも確認した。`original_spelling_rejection_is_final` により、一意に選んだ元ファイルが新 raw モデルで不受理なら、供給する取得結果を任意に変えてもモデルの診断と提出は通らない。旧 C651 の弱い局所関係に対する定理自体の反証ではない。

C651 の [README](https://github.com/momota1029/yulang/blob/c1b0fae49c157e80c7260a5883cb5bea40f988ce/notes/design/i136-c651/README.md) は、第1節の局所 `PackedEntry`・`LoadedMethods`・`StaticWritten` と元入力だけの `input_only_iff651` をすでに区別し、固定リンクも訂正済み。再編集していない。

## I-134 の固定前調査

`finite_ceiling_has_local_update` と `incremental_validation_exact` は既存有限 row core で、未固定の点に exact row を足すと届く前駆点の旧最大行だけがその row との積集合になることと、実現可能性の局所検査を示す。`insert_conflict_count` と `clear_conflict_count` は重複のない頂点リストで、同じ exact key を veto する到達済み anchor の個数を一つずつ更新する。行が同じでも veto が1件と2件だと一方を消した結果が異なる。`replacement_conflict_delta`・`exact_key_reenters_ceiling_after_one_replacement` は既存の行を入れ替えた際の増減と、表示条件が同じ場合に本当に最後の veto が消えて exact key が戻る条件を与える。異なる anchor の書き換え順は独立。いずれも I-134 の最終命題・作業周を始めない。

## 検証

Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。新しい 137 宣言は標準三公理内、局所対照 118 件。表は固定コミットの全文ログ。公開枝からソースを再取得し、固定した元入力と依存に対する別出力で各ログがバイト一致した。全 Lake、`tools/verify-lean.sh`、新しい本番 Rust テストは実施していない。

| 範囲 | 厳格宣言 | 対照 | ログ | SHA-256 |
| --- | ---: | ---: | --- | --- |
| argument-site | 19 | 17 | [全文](https://github.com/momota1029/yulang/blob/ea27e4bee3becb42d97cf33b9b9c7f7bfa2ce3b3/notes/handoff/dots-cycle-669-argument-site-replay.txt) | `8fbe487867ca4853ce244f398e81b18dc04a5aca0d7217ba90570f23f50eb3db` |
| call-envelope | 14 | 14 | [全文](https://github.com/momota1029/yulang/blob/e6f416906e8a382d9a14a9132dcd9e3d0d834dde/notes/handoff/dots-cycle-669-call-envelope-replay.txt) | `1d2aba157f13178d9818acf8587493c83f7f3e33a135132d65c809d171f25c6b` |
| submission | 6 | 10 | [全文](https://github.com/momota1029/yulang/blob/77a37714e990cc860c50830a2864a98cb273d36b/notes/handoff/dots-cycle-669-submission-replay.txt) | `7920400e938c6e27312b9788df2b7c4680c1173f5e3cb110dde6bb2c85c3804b` |
| binding-site | 12 | 12 | [全文](https://github.com/momota1029/yulang/blob/7ebd0ae463867e40246bb058158c25cb4976388c/notes/handoff/dots-cycle-669-binding-site-replay.txt) | `e88b14a1db730cae7967e1dc68304e55bbd95f9bf7fdeee8d0ff698db58026ff` |
| relocation | 36 | 10 | [全文](https://github.com/momota1029/yulang/blob/3ecdb47fcdbe771c6428d00bcc280ac06afa9971/notes/handoff/dots-cycle-669-relocation-replay.txt) | `6715dc2137625cacc326eb07f351d32f80beb7c6f6f67766ba8a03bb853a992d` |
| incremental-anchor | 7 | 7 | [全文](https://github.com/momota1029/yulang/blob/17442bff6886ae64466e4e786eb0a685b578ac2e/notes/handoff/dots-cycle-669-incremental-anchor-replay.txt) | `aef22f017d821e95d50621701c339f26cba2ca92ae135d88ea55b04ebd64cadf` |
| anchor-counts | 8 | 6 | [全文](https://github.com/momota1029/yulang/blob/d1d9a51be12dcaf9f655bd60a8d64751aaa18a1e/notes/handoff/dots-cycle-669-anchor-counts-replay.txt) | `fcedd2a102e1340cf026a227d46e72b06638ef148dc9cf0c39acde137d563487` |
| full-submission | 6 | 10 | [全文](https://github.com/momota1029/yulang/blob/f6da6b7d164858bce3c8817a5cfe1566486e23eb/notes/handoff/dots-cycle-669-full-submission-replay.txt) | `9962a400f59a3f46b4277a2e0746bfdcb1bc353630605596e68b78b5893cef77` |
| admission-reason | 4 | 7 | [全文](https://github.com/momota1029/yulang/blob/755943626d496980f12db3f0462f8b868e67c9a5/notes/handoff/dots-cycle-669-admission-reason-replay.txt) | `6e4acfbef09bda549c1332924e1ada542724001cefa79b7b8aa25a58c29ba685` |
| legacy-span | 4 | 7 | [全文](https://github.com/momota1029/yulang/blob/e24efd4ec429783fd61e2950fc50fb2dff6cca55/notes/handoff/dots-cycle-669-legacy-span-replay.txt) | `b34cfb81e43089b0b14b8962bb7afdaae6397f26eefb2fbcff732ac6b891e48a` |
| recovery-relocation | 10 | 9 | [全文](https://github.com/momota1029/yulang/blob/da6ca5ce31b01f2584bb5fe5b430cdce48af57ca/notes/handoff/dots-cycle-669-recovery-relocation-replay.txt) | `a7ca8b5859899a71290e0386f26bc9ebcf6414ed21c53208a6603e876808b9b4` |
| window-limit | 5 | 4 | [全文](https://github.com/momota1029/yulang/blob/1e9fa8b29224cca9e5f70091ffe1635e0a10b98a/notes/handoff/dots-cycle-669-window-limit-replay.txt) | `07c0fc822b9d64d2d085da4b0a83c78fab439b759d1e273acf6456f0dcb77a67` |
| anchor-replace | 6 | 5 | [全文](https://github.com/momota1029/yulang/blob/37314a6d7535baf6bd3c4955be7e53001c756339/notes/handoff/dots-cycle-669-anchor-replace-replay.txt) | `779c6136f27d6f3a95becefe3c96ad2565377ec5ab09e711710ea2129da8ce54` |

## 実 Rust と次の最短手順

`Owner662/run.sh` は現行統合の checkout と原本・依存の固定を確認後、`Cargo is not installed`（exit 127）で停止した。同じ `ParsedFile` の direct-root BindingStatement からの三範囲と、同じ値からの回復は新規観測なし。旧監査の8原本は同じ Rust ソースに対する粗い観測で、強い三範囲・同じ owner の代用にはならない。既存の [実パーサー照合ノート](https://github.com/momota1029/yulang/blob/c1b0fae49c157e80c7260a5883cb5bea40f988ce/notes/questions/2026-12-06-i137-c662-parser-observation.md) を更新せず利用する。新しいユーザー判断は求めない。

次は (1) 既存 comparator の最後までの実行で、実パーサーから同一 parse の木と回復を得る、(2) `full_entrypoints_with_independent_source_contract` の取得契約を元ファイル束と出現だけから両方向で実証する、(3) 本物の C651 静的診断／提出と原本束をつなぐ。この三つのうち (1) は未達、(2) は仮定を外しておらず、(3) は旧窓の範囲を除いて未接続。I-137 は未固定・未完了。

パケット 64 追加パス、最終周報1、心拍更新1。書き込みは `work/dots-main` のみ。凍結 Lean・旧原本・spec・Rust・CI・統合枝には変更なし。
