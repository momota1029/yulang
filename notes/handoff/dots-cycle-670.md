# Yulang dots C670：旧静的診断の実行を再現し、原本と構文取得の境界を分けた

開始 2026-12-06T09:32:39.043Z、固定 2026-12-06T10:22:47.998Z（50.15 分）。統合 `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c`。前周 `c69f91c01000ca8ef89ac738c331f0471404d570`。I-137 は未固定。使用量の枠は不明。

## 旧 C651 の診断と提出を再生

- C651 の固定 `e6bdab26ea1c7767eaadc4b89bbf67018ae19705` から、15 個の完全な Git blob を照合し、元の名前空間のまま依存部分を再構築した。窓読みだけでなく、旧ローダー、字句 pack、旧静的走査、`runPilot651` と `checkPilot651` の診断側を再生した。C648 の正常解決だけは対象外のため不活性な別枠であり、全 C651 ビルドや正常解決の再検証を主張しない。
- C650 独立監査の entry・winner・private spare・clean spare の原本を一致させた。entry の lexical ordinal 21 と元窓 [1145,1202)、実際にロードした private impl の余分な method `wrong` の診断を、固定した scanner から取得した。role [751,759)、署名 [774,779)、spare の impl [67,75)、余分な method [131,136) を比較した。清浄版にはこの診断が出ない。
- 旧 C651 の実行・提出の診断結果は、開いたコメント内の末尾と `if else` を受理し、`extra-space` を拒否した。修理モデルは、**旧 scanner から実際に算出した同じ診断**と**旧 pack から得た元の行・範囲**を使い、この三対照の判定を反転させた（供給した mock CST による確認）。no-call・行コメント・ordinal ±1・別ファイル・同じ packet の重複は拒否、前方 UTF-8 と選出不能でも実在する呼び出しは受理。正常経路の保存は抽象入口の定理で、旧正常 backend の再生ではない。

## 新しい境界を局所 Lean で確認

- `same_parser_product_supplies_bytes_and_known_recovery`：許可された入口では原本 path/bytes・同一モデル product の root と既知回復がそろい、選出した同一 owner や窓に干渉する回復はない。二つの別々の user payload を混ぜる API ではない。実装側の producer が実 Rust の同一物を使った証明は別である。
- `repaired_projected_diagnostic_exact`：任意の入力束・出現・静的報告で、算出された旧非空 packet と、元の pack を実際に得た同じ出現に対する適合取得物が必要十分。提出は packet の正確な値を調べ、名称や ordinal のすり替えを許さない。供給条件を除いた最終命題ではない。
- `actual_loader_ignores_unread_original_bytes` と `real_packed_static_scope_controls_all_tokens`：旧ローダーが読む直下の子を元の directive から取り、範囲外の既存ファイルのバイトだけを替えても、定理の条件下で旧 pack と static token 確認は同じ。監査原本で未読込の不正 UTF-8 置換を再現。ファイルのパス自体を追加・削除する主張ではなく、空の `winner/mod.yu` を追加した場合も別レイアウト競合として拒否する。
- `native_select_uses_same_node_ordinal` と `both_endpoint_values_ignore_root_tokens`：任意の root 一覧から token だけ消しても、このモデルでは選ばれる node、node-only ordinal、回復 veto、実行・提出値は同じ。生 child index は動く。実 Rust の `SourceNode::children` を使う次段に不要な raw token 全一覧を要求しない。
- `accepted_frozen_packet_lifts_from_one_selected_product`：この組合せでは元 path/bytes/範囲が一致しても、選んだ構文環境を報告した同じ取得物でなければ診断は通らない。環境キーの一致だけで実構文木や import の真正性を保証しない。
- `admitted_call_coordinates_lossless_if_source_is_native_sized`：選択したバイト配列が 32-bit 範囲内なら、元窓と三子の端点は正確に表せる。root node などの個数を別に制限した場合の座標も確認した。回復レコードの通番上限は独立であり、勝手に「回復なし」としない。
- `equivalence_reduces_to_the_single_native_completeness_direction`：元バイトと旧 scope の限定した綴りに対する逆向きは証明した。残る方向は、その綴りと元の出現から、実際の構文解析で対応する一個の product を取得できること。raw-only の正例と、取得がないため両実行入口を拒否する対照で、仮定を分離した。

- 通常の名前なら、`my` 後に1字以上の横空白がある範囲で、等号前後の任意の横空白から同じ元の束縛名を得る。125通りの組と、実原本のタブ・空白5変種を検証した。13原本の元バイト予測表も出力し、companion 追加版だけ旧 pack が選ぶ ordinal が21から22に動く点を確認。Rust の新観測表ではない。

## I-137 の受け入れ条件との照合

旧入口と固定監査原本の静的診断、空白・字句誤受理の修理モデル、局所の厳格監査まで。旧命題 `ScopedDiagnosticOccurrenceI136651` は元の診断受理を述べ、実構文木との一致を要求していないので、誤受理の再現を**旧命題そのものの反証とは数えない**。旧 README と旧証明は変更していない。最終命題の固定、実パーサーとの同値性、元の正常 backend の再生は未達。

## I-134 の固定前

元ファイルから指定された body 窓に限り、リテラル `true` と `family::operation()` を厳密に分け、実 kernel の空行/正確な singleton に写した。元の family と operation の UTF-8 窓を証明し、同じ family の別 operation の宣言では通さない。仕様の名前解決や body 範囲を決める定理ではない。
`supported_row_check_with_original_body_anchors_exact`：対応する有限フローで、与えられた body 窓が真の body を読める場合だけ、既存の行ソルバーにその exact anchor を渡す。明示された pure body と anchor 未設定は異なる。
`fast_original_insertion_matches_late_full_rebuild_for_a_valid_new_body`：未設定点に可視の原本を一つ足す場合の局所比較は、元バイトからの全再構築と同じ。旧状態と body 窓は明示の前提。
I-134 の最終命題も固定周の計数も始めない。構文・型・kind・役割選出までの接続はしていない。

## 検証

Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。新しい 84 宣言の公理は `propext`・`Classical.choice`・`Quot.sound` の範囲内。局所対照 99 件。公開済みパケットを読み戻し、別の出力へ再実行した全文ログが一致。全 Lake と `tools/verify-lean.sh` は未実施。

| パケット | 宣言 | 対照 | 全文 |
| --- | ---: | ---: | --- |
| immutable-product | 3 | 10 | [ログ](https://github.com/momota1029/yulang/blob/612bf153eb3aadf42bb20fbf239ad4fb2bad835e/notes/handoff/dots-cycle-670-immutable-product-replay.txt) · `c55d69e15c85e99cd71da5491cb288675f80be5977a241a64965c312bea021f9` |
| static-origin | 10 | 10 | [ログ](https://github.com/momota1029/yulang/blob/589d72c71e336c5a89fa209c36eb2374f68e7434/notes/handoff/dots-cycle-670-static-origin-replay.txt) · `fac377bcf1e3cdc3c7cc6472f1cdd1c74c43577b22f71b1d3da8c56b644d06ad` |
| unread-bytes | 8 | 6 | [ログ](https://github.com/momota1029/yulang/blob/93cd2679c1669de68204c3ebe77c3bb71fde8ccb/notes/handoff/dots-cycle-670-unread-bytes-replay.txt) · `20e8237b5ed12e7504141e8241b27906c29b60a1e777c0922875326e47e6a14e` |
| frozen-static | 8 | 14 | [ログ](https://github.com/momota1029/yulang/blob/1e4ec408db75f521161dd8d19c8ed96e4260716f/notes/handoff/dots-cycle-670-frozen-static-replay.txt) · `5f1fc0127ea8c5c8c9e114059cae767757b2559ad37bcdddf5d8cf7a048cc768` |
| native-legacy-loader | 12 | 7 | [ログ](https://github.com/momota1029/yulang/blob/d601684c12bbf412df96c911712e991c242c39e3/notes/handoff/dots-cycle-670-native-legacy-loader-replay.txt) · `ac5bafda42fd0adc18925db30ec29829c06c58f50abca73822d7e5a0fa436a10` |
| node-only-catalogue | 9 | 7 | [ログ](https://github.com/momota1029/yulang/blob/067e893e257ac0ba1d4a87b6ac931e5537d66193/notes/handoff/dots-cycle-670-node-only-catalogue-replay.txt) · `f8016002e791c65c5ea4c33e31bc5b4cee9bcc9bef25c883957b4ada6467f2fc` |
| selected-environment | 5 | 7 | [ログ](https://github.com/momota1029/yulang/blob/93c4ecce4c2718494b7b44d9ec48168b52f86356/notes/handoff/dots-cycle-670-selected-environment-replay.txt) · `303266736b6f2cd2ece993cc4687eebea5c8ab731db7be1d7bd90730c1f46032` |
| coordinate-fit | 4 | 7 | [ログ](https://github.com/momota1029/yulang/blob/5a5276b59a9c28893d59796abb3c663887dc9a15/notes/handoff/dots-cycle-670-coordinate-fit-replay.txt) · `a26f39cbe687eae121833b3ccec263e364f8775a403a5a45c4b233eae0694907` |
| authored-body | 9 | 6 | [ログ](https://github.com/momota1029/yulang/blob/a0de48483368e206badbee66c5bf800c857905d2/notes/handoff/dots-cycle-670-authored-body-replay.txt) · `3451c218679dd67349b968e5ba9ffc98069595d17537817bf6c51530b70883dc` |
| source-anchors | 3 | 6 | [ログ](https://github.com/momota1029/yulang/blob/4837f8e0a7bdc7ccad5ce555d7425613ac7d206c/notes/handoff/dots-cycle-670-source-anchors-replay.txt) · `2ded2fb1e6f65e3fd9de2ee0f33b5239dd0a4f33fe10640769cd00abe6604c00` |
| raw-completeness-gap | 6 | 6 | [ログ](https://github.com/momota1029/yulang/blob/2caed28b65e435800bbe8e486ac56fd156a53e81/notes/handoff/dots-cycle-670-raw-completeness-gap-replay.txt) · `1078aa51cb248cb257402dc9205abbc6bfd572d7710bb5aaf4fc30eb1102156a` |
| incremental-source | 4 | 4 | [ログ](https://github.com/momota1029/yulang/blob/c174d1c4b792d31deedb6147f1b82e21b9bea048/notes/handoff/dots-cycle-670-incremental-source-replay.txt) · `d9b31f13c0aedcab8349e4356425576cb885ee158641b657092d0b65442b7586` |
| binding-whitespace | 3 | 9 | [ログ](https://github.com/momota1029/yulang/blob/9aa04c3fb22c7c7aaa5d0cbc688a4388a745f7b4/notes/handoff/dots-cycle-670-binding-whitespace-replay.txt) · `186414ca7208c17a61d7a511a97b6e5cad7e11374c03548fda02db9c2f664585` |

## 実 Rust は未検証

現行統合の [既存 Core CI](https://github.com/momota1029/yulang/actions/runs/47583327097/job/145872554436) は Rust を取得したが、宣言テストの `cargo fmt --check` で停止し、workspace check は未実行、比較器の新しい成果物もなかった。ここで repo の整形や CI は変更していない。クラウドに Cargo/rustc は見つからず、C669 の実行は exit 127。C670 に実 Rust の新規観測なし。[実機再現の引き継ぎ](https://github.com/momota1029/yulang/blob/2caed28b65e435800bbe8e486ac56fd156a53e81/notes/design/i137-c670/native-handoff.md)に原本を照合する手順をまとめた。前周の比較依頼をそのまま使い、重複質問は出さない。

残るのは (1) 固定 `Owner662` を実行して同じ `ParsedFile` の root と `try_structural_recoveries` を得る、(2) 取得物を上記の狭い範囲の独立関係へ結ぶ、(3) 本物の正常 backend を含め最終命題へ合成する。旧静的経路を再生できたことと、新 Rust との一致は分ける。

パケット 61 追加パス、最終周報1、心拍更新1。反映先は `work/dots-main` のみ。元 Lean・Rust・CI・spec・統合枝は変更なし。
