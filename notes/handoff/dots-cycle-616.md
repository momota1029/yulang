# Yulang C616: S2とS4で同じ再帰宣言の一覧を使う

I-116 の作業ブランチ `work/dots-main`。C615終端 `13a75e55c3c5b0cf596cd0a20ff3537153334150` から開始して約 50.03 分。使用量は不明。言語の規則や独立した参照は変更していない。

## 変更と確認
元ソースに位置を付けた一覧から再帰宣言を一度抽出する。S2 の制約と S4 のスキーム、再帰呼出しの参照先は、元の順序・所有者・spanを持つ同じ一覧を使う。名前付き項目は最初に一致する元の enum 宣言の位置を保つ。
全ての元バイト列・呼出し番号について、S4 の全スキーム、準備済みの割当、候補列、完全な報告と配線が C615 と一致する。物理番地・旧形式の両検査も、任意の申告について同じ結果を返す。これは既存の健全性・完全性の証拠を保つ補助であり、主要性や新しい意味の宣言ではない。
同じフィールド名 `next` の `loop` と `spin` は所有者10・11のまま。呼出し12・13の二つの Keep は通り、報告を取り違えると両検査で拒否する。対応する二つの Label は従来と同じ K2 停止を返し、それぞれの実所有者を区別する。

## 読み戻し検証
新規3モジュールと名前付き定理17件を GitHub から取得して公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) で `-j 1 --trust=0 -DwarningAsError=true`。使用公理は propext・Classical.choice・Quot.sound のみ。4,582ソースを固定、既存出力4,371を再利用、211を厳格再構築し、失敗・未解決0。
再検証したバイト入力240件（保存原本73、独立合成32、生成135、準備成功187、受理99）、無関係な役割宣言を足した4対照、上記の二所有者の受理と停止の対照。予約63→62の順序、反転の拒否、曖昧な子、物理番地と旧形式、遅い出力不一致、壊れた入力、別呼出しの報告差替えも確認した。
新しい入口3本の実行定義から古い S4 の再帰一覧の生成と項目検索へ到達しないことを構造検査。速度改善や全体ビルドの結果は主張しない。
- [監査 A](verification/c616/published-A.txt)・[監査 B](verification/c616/published-B.txt)・[バイト試験](verification/c616/published-runtime.txt)・[K2対照](verification/c616/published-dual-k2.txt)・[再現手順](verification/c616/README.md)

### 監査した定理
- `direct_recursive_rows_recover_original_position_and_span_in_order`（既存の判定・証拠を保持する補助）
- `the_S2_recursive_list_is_exactly_the_original_S4_recursive_roster`（既存の判定・証拠を保持する補助）
- `reading_the_original_recursive_operand_from_the_same_roster_preserves_identity`（既存の判定・証拠を保持する補助）
- `sharing_the_recursive_list_preserves_the_entire_ranked_correlated_scheme`（既存の判定・証拠を保持する補助）
- `the_direct_named_search_keeps_the_first_exact_original_source_position`（既存の判定・証拠を保持する補助）
- `two_actual_same_field_recursive_calls_choose_their_own_written_owner`（既存の判定・証拠を保持する補助）
- `shared_source_roster_preserves_preparation_and_the_entire_principal_assignment`（既存の判定・証拠を保持する補助）
- `same_roster_preparation_preserves_full_ordered_typed_seats`（既存の判定・証拠を保持する補助）
- `source_roster_entry_equals_the_original_ranked_entry_on_all_bytes`（既存の判定・証拠を保持する補助）
- `source_roster_preserves_every_ranked_complete_report_and_ordered_wire`（既存の判定・証拠を保持する補助）
- `source_roster_keeps_the_oldest_original_file_pair`（既存の判定・証拠を保持する補助）
- `roster_physical_gate_preserves_every_claim`（既存の判定・証拠を保持する補助）
- `roster_legacy_gate_preserves_every_claim`（既存の判定・証拠を保持する補助）
- `roster_physical_gate_recovers_authored_file_and_all_written_slots`（既存の判定・証拠を保持する補助）
- `roster_legacy_gate_recovers_authored_file_and_frozen_legacy_evidence`（既存の判定・証拠を保持する補助）
- `roster_gate_keeps_real_original_one_and_two_write_acceptance`（既存の判定・証拠を保持する補助）
- `roster_gates_reject_reports_from_a_different_written_call`（既存の判定・証拠を保持する補助）

## 照合と限界
既存のYulang2の監査資料で候補のなし・一つ・複数の区別、旧 where と現仕様の差を確認したが、旧実機の意味を新規には採用しない。Yulang2/Rust実機、完全なLake/CIは未実行。Rust・仕様・K2の規則・統合ブランチ・凍結範囲には変更なし。
次の候補は、一つのファイル内の複数呼出しで準備を共有し、失敗や重複を含む当初の番号順で従来どおりの結果を返すこと。今回の入口には未採用。
