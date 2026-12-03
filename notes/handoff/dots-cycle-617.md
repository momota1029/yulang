# Yulang C617: 同じ元ファイルの複数呼出しを順序つきで検証する

I-116 の作業ブランチ `work/dots-main` のみ。基点 `6a497389eadae765729a18a33fe9b44757d53f69`。経過約 50.02 分、使用量は不明。

## 変更
同じ元ファイルを繰り返し解析せず、字句の証拠、実装・再帰宣言の一覧、型付き宣言、S2の予約を一度用意して共有する。各位置に固有のスキームと割当をその呼出しで計算する。外部から型付き表、事前選出した候補や Packet を渡す入口はない。
どの元バイト列・呼出し番号リストについても、個別の C616 入口で順に計算した完全な報告と配線の列と等しい。順序、重複、不正な番号、読めないファイルによる失敗は全て保持する。同じ番号の評価を一度にする版でも、評価済みの失敗は正確に保持し、同じ長さ・同じ順で返す。物理・旧形式の申告チェックはファイル準備を共有するが、番号ごとに一つの真偽を流用しない。
申告列の各位置では、その位置の実呼出し・報告・全配線への従来の証拠を物理／旧形式それぞれで回収する。手続の同値化による既存の健全性・完全性の保存であり、主要型や新規の意味規則の主張ではない。

## 公開ソースで検証
公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)、`-j 1 --trust=0 -DwarningAsError=true`。GitHubから3モジュールを別の作業域に取得し、名前付き定理12件を再実行。計数用の独立した補助3件も再検証。公理は propext・Classical.choice・Quot.sound のみ。固定ソース4,585、既存出力4,371を照合し再利用、214を厳格に再構築して失敗・未解決0。
旧の単発アーカイブ240件を再検証した上で、同じ240箇所を175の元バイト列にまとめ、重複と不正番号を足した765位置の結果、各検査の489申告を個別の C616 入口と比較した。同名フィールドの二つの再帰定義、順を変えた呼出し、別呼出しの報告、空リストと壊れた入力も対照にした。実際の書込み先だけを移すと旧形式でのみ通り、raw番地またはraw手順を変えると両方で拒否する。
別の計数用の実行モデルは、同じ765返却位置に対して175のファイル準備と346の有効な重複除去後の呼出し位置処理を示す。ここでの位置処理には拒否される位置も含む。これは明示した処理の計数であり、実測時間やコンパイラの速度ではない。
- [準備の監査](verification/c617/published-A.txt)・[一括照合の監査](verification/c617/published-B.txt)・[バイト列試験](verification/c617/published-runtime.txt)・[計数モデル](verification/c617/published-count.txt)・[再現手順](verification/c617/README.md)

### 監査した本体の定理
- `preparing_from_the_shared_source_matches_the_single_original_preparation`（元の判定または証拠を保持する補助）
- `memoized_source_index_keeps_its_exact_value`（元の判定または証拠を保持する補助）
- `memoized_batch_preserves_every_position_even_when_repeated_or_missing`（元の判定または証拠を保持する補助）
- `original_entry_from_shared_source_keeps_every_original_one_call_result`（元の判定または証拠を保持する補助）
- `batch_preserves_order_duplicates_and_failures_for_every_original_byte_list`（元の判定または証拠を保持する補助）
- `batch_index_from_source_does_not_replace_the_written_call`（元の判定または証拠を保持する補助）
- `batch_physical_claims_keep_every_original_verdict_in_order`（元の判定または証拠を保持する補助）
- `batch_legacy_claims_keep_every_original_verdict_in_order`（元の判定または証拠を保持する補助）
- `batch_exact_on_the_real_dual_owner_input_with_an_invalid_and_repeated_call`（元の判定または証拠を保持する補助）
- `batch_physical_position_recovers_its_own_written_file_and_complete_wire`（元の判定または証拠を保持する補助）
- `batch_legacy_position_recovers_its_own_written_file_and_frozen_evidence`（元の判定または証拠を保持する補助）
- `memoized_batch_is_exactly_the_original_one_call_map`（元の判定または証拠を保持する補助）

## 照合と限界
監査済みYulang2資料の候補なし・一候補・複数候補と旧 where の区別を参照した。本周は既存 I-116 の個別入口への等価化で、旧処理系の意味を採用していない。Yulang2/Rust 実機・全Lake/CIは実行していない。K2、独立した元の定理、仕様、Rust、統合枝は未変更。
次の候補は検査側でも同じ呼出し番号の結果を共有しつつ、同じ番号への異なる申告にはそれぞれの真偽を返すこと。今回は未採用。
