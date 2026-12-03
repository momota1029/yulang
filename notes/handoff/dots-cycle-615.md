# Yulang C615: 実装一覧とソース上の通し番号を同じ走査から

作業ブランチ `work/dots-main` のみ。I-116 の意味は変えていない。C614終端 `8428aff239a74b697b295ffeec0fcc5eb309ce99` から開始、検証・報告まで約 50.03 分。使用量は不明。

## 変更
一回の末尾再帰走査で、元の実装宣言の名前・位置・span・通し番号の一覧と、各ソース位置での先行実装数（S2 の予約に使う通し番号）の表を両方作る。照合に関係しない実装でも元のルールどおり数える。末尾を越える照会の値は元と同じで、存在しない所有者を作らない。
同じ字句の証拠から S3 の宣言と S2 の予約を作り、S4 に元と同じ相関を保つスキームを渡す。独立した元の参照は変更しない。元バイト列・呼出し位置の全てについて、S2 の行・辺・物理番地・予約順、S4 の完全なスキーム、準備済みのモデル、最後の報告と配線が同じ。物理・旧形式の判定は任意の申告について同じ。これは既存の健全性・完全性を保存する補助結果であり、新しい言語意味や主要性を定める結果ではない。
本物の原文で所有者7・通し番号2の予約は whereResult 63 → implResult 62 の順を保つ。順を逆にした申告を拒否することをLeanで証明した。出力一個と二個の実陽性、および別の実呼出しから報告だけを移す陰性も確認した。

## 読み戻しによる検証
二段の公開ソースを読み戻し、5モジュールと名前付き定理25件を公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) の `-j 1 --trust=0 -DwarningAsError=true` で別の作業域から検査した。使用公理は propext・Classical.choice・Quot.sound のみ。固定依存4,577ソースのうち出力4,371を再利用、206を厳格に再構築し、失敗・未解決0。
実バイト入力240件（保存原本73、独立合成32、生成135、準備成功187、受理99）。無関係な役割宣言の4対照、複数の子での曖昧さ、非対応実装の挿入による順位変化、物理番地と旧形式の違い、遅い出力不一致で子の書込みのみ残る例、K2停止、壊れた入力、別呼出しの報告への移植拒否も確認した。
別の読み戻し検査では75件の元の S2 Prefix を受理し、予約の所有者・通し番号・種別・番地・印・raw span を一つずつ変えた1,590件を旧・新いずれも拒否した。 [追加検査](verification/c615/published-prefix-mutations.txt)。
入口3本から古い先行実装数の関数に到達しないことを定義の参照でも確認した。一般の速度改善や Rust の実測は主張しない。
- [監査 A](verification/c615/published-A.txt)・[監査 B](verification/c615/published-B.txt)・[バイト試験](verification/c615/published-runtime.txt)・[再現手順](verification/c615/README.md)

### 監査した名前
- `prefix_ranks_include_the_end`（既存の判定・証拠を保存する補助）
- `prefix_rank_at_any_in_bounds_statement_is_its_exact_original_count`（既存の判定・証拠を保存する補助）
- `safely_indexed_table_agrees_with_original_prefix_count_even_past_end`（既存の判定・証拠を保存する補助）
- `the_cached_prefix_rank_keeps_every_reservation_field_including_false_sites`（既存の判定・証拠を保存する補助）
- `one_ordinal_table_keeps_all_rows_edges_addresses_and_ordered_reservations`（既存の判定・証拠を保存する補助）
- `the_shared_s2_ordinal_table_is_exact_for_every_original_file_and_call`（既存の判定・証拠を保存する補助）
- `original_ranked_prefix_has_both_authored_kinds_at_one_real_owner`（既存の判定・証拠を保存する補助）
- `the_ranked_s2_checker_accepts_exactly_the_same_candidate_prefixes`（既存の判定・証拠を保存する補助）
- `fused_walk_exactly_reproduces_both_original_projections_after_every_prefix`（既存の判定・証拠を保存する補助）
- `fused_scan_keeps_the_full_entry_list_and_each_s2_ordinal`（既存の判定・証拠を保存する補助）
- `one_lexical_receipt_and_its_exact_ranks_preserve_the_entire_original_S4_scheme`（既存の判定・証拠を保存する補助）
- `exact_ranked_preparation_keeps_the_original_principal_result_and_declarations`（既存の判定・証拠を保存する補助）
- `ranked_roster_keeps_the_original_seats_and_authored_scan`（既存の判定・証拠を保存する補助）
- `ranked_entry_keeps_the_original_indexed_entry_and_single_scan`（既存の判定・証拠を保存する補助）
- `ranked_entry_is_exactly_the_C614_entry`（既存の判定・証拠を保存する補助）
- `rank_reuse_preserves_complete_ordered_report_and_wire_on_every_input`（既存の判定・証拠を保存する補助）
- `the_ranked_entry_is_exactly_the_independent_old_canonical_pair`（既存の判定・証拠を保存する補助）
- `the_ranked_physical_checker_keeps_every_claim`（既存の判定・証拠を保存する補助）
- `the_ranked_legacy_checker_keeps_every_claim`（既存の判定・証拠を保存する補助）
- `the_ranked_physical_gate_recovers_the_original_file_and_exact_slots`（既存の判定・証拠を保存する補助）
- `the_ranked_legacy_gate_recovers_the_same_original_frozen_evidence`（既存の判定・証拠を保存する補助）
- `the_fused_preparation_really_delivers_the_two_written_slots_to_S4`（既存の判定・証拠を保存する補助）
- `ranked_gate_has_real_original_one_and_two_write_positive_calls`（既存の判定・証拠を保存する補助）
- `ranked_gates_reject_a_report_from_a_different_authored_call`（既存の判定・証拠を保存する補助）
- `the_ranked_s2_check_rejects_order_reversal_on_the_real_two_site_input`（既存の判定・証拠を保存する補助）

## Yulang2 との照合と残り
既存の監査で候補がない・一つ・複数の場合の区別と、旧処理系における where の差を確認した。今回は I-116 の既存判定への完全な等価化で、Yulang2 の where の意味を取り込んでいない。Yulang2/Rust 実機、完全な Lake ビルドや CI は実行せず、凍結範囲・K2・仕様・統合ブランチは未変更。
次は S2 と S4 の再帰宣言の一覧を共有し、同じフィールド名を持つ別の再帰定義の元位置を取り違えないことを確かめる。この候補は今回の入口に未採用。
