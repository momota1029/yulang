# Yulang C671：旧診断の順序と原本、正常経路の保存

開始 2026-12-06T10:32:41.701Z、周報 2026-12-06T11:22:49.840Z（50.14分）。統合 `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c`。前周 `49481bea3405eca158253f964e9de34fec09133a`。この周の使用量の枠は不明。I-137/I-134 の最終命題は固定していない。

## 実監査原本から得た静的報告

C650 の独立監査と同じ原本を使い、1・2引数、`my`・`pub`、欠落・余分の8ケースで、旧 C651 と修理モデルの実行・提出を照合した。旧監査があらかじめ記載した四つのトークン範囲（役割宣言、impl見出し、署名、違反または期待する method）をすべて原本 UTF-8 と比較した。

`wrong-only` では欠落→余分の順で二件。並べ替え、片方を落とす、重複、未読込の同一バイトファイルへの出典の差し替えは拒否した。差し替えた文字列が原本から同じ綴りで取れても受理には足りない。既定実装ありの2例と未読込の負対照には静的診断なし。 [検証ログ](https://github.com/momota1029/yulang/blob/1d262de20a72def49d33bcd3ba98bd69fe6044e5/notes/handoff/dots-cycle-671-diagnostic-packet-replay.txt) · 4宣言・23対照。

## 実構文木に残る片方向

`function_exact_on_nonempty_static_slice` と `diagnostic_completeness_iff_run_on_the_written_nonempty_slice`：同じ原本束・出現に対し、独立な綴りと旧走査の非空 packet がそろう場合の取得成功を示すことと、実行・提出でその厳密な診断を得ることが同値。旧走査だけで誤った綴りを通さない。旧走査に非空 packet がなければ構文取得なしでも診断を返さず、正常経路は別扱い。 [検証ログ](https://github.com/momota1029/yulang/blob/aac31ea4b558303fc514b3fda687c57d4fd916d9/notes/handoff/dots-cycle-671-nonempty-diagnostic-slice-replay.txt) · 4宣言・5対照。

## 旧固定版の原本と依存を照合

旧 C651 `e6bdab26ea1c7767eaadc4b89bbf67018ae19705` の元の Goal651 まで、4,708ファイルの Git blob と実際の Lean `--deps` を照合した。原本抽出と依存表は公開ファイルから別出力でも一致した。これは原本の広い照合であって、新しい Rust の実行ではない。 [検証ログ](https://github.com/momota1029/yulang/blob/256345ada3b1ef34090dfb487d4d70683abf6f11/notes/handoff/dots-cycle-671-archive-source-manifest-replay.txt) · マニフェストと依存照合。

### 旧正常経路と修理モデルの合成

固定元の Lean 依存4,708個のうち、3,881個は元ソース、記録済みの厳格ビルド情報、実オブジェクトを再照合し、残る827個は厳格に再コンパイルした。元の正常 backend を省略せずに合成し、公開版から別出力へ再実行してログも一致した。companion 原本では、余分な method は `spare.yu` の同じ [131,136) にあるが、entry の役割名と署名は [824,832) と [847,852) に移るため、束ごとの診断を使った。

`joined_model_keeps_the_actual_archived_normal_backend`：固定元のローダー・正常解決器・配線と出典の完全な値を、修理モデルで取得物がないときもそのまま返す。役割、field、companionを原本から再現。逆に実際に読み込んだ静的欠陥がある3例は、取得失敗を正常経路への迂回に使えない。`joined_model_agrees_with_diagnostic_projection` は同じ固定版の非空診断を保つ。余分空白・コメント内・不正引数を含む静的対照で使う構文取得物は制御モデル。 [検証ログ](https://github.com/momota1029/yulang/blob/29a6a33e5e21a6c16af1f0a4a54e6cadcffc8098/notes/handoff/dots-cycle-671-original-normal-joined-replay.txt) · 7新宣言・26対照、C670の8宣言も再監査。

### 独立な元の関係への引き継ぎ

`archived_domain_equivalence_from_fixed_gate_relation` は、固定した構文条件とガードが一致すれば、入力に候補や配線を追加せず、旧版の独立元関係へ両方向で引き継ぐ。診断側だけ綴りを要求する。元 `scoped_diagnostic_occurrence_holds651` と `input_only_iff651` は固定原本から再監査した。旧命題の語彙はそもそも実構文木との一致を含まないため、旧誤受理はその命題自体の反証ではない。 [検証ログ](https://github.com/momota1029/yulang/blob/2298e9f48d93bc07bf96dd6dec53c9cb7aaab7a2/notes/handoff/dots-cycle-671-archive-source-domain-replay.txt) · 新規2宣言・旧2宣言を監査。

### 非空の診断側だけの残件を旧の独立関係へ接続

`original_domain_and_composed_result_under_diagnostic_only_completeness`：実旧版の正常経路を使う合成に、非空診断かつ元の綴りがある場合の native completeness だけを仮定すれば、元の独立な結果関係と両方向に対応する。空・読み取り失敗側では使われないガードを補っても正常結果や失敗を変えない。原本対照で、きれいな束は取得なしでも旧出力を保持し、同じ綴りの欠陥束では取得失敗を補わないことを確認した。 [検証ログ](https://github.com/momota1029/yulang/blob/af3a7812e42fe3552543d11529932402b45ee190/notes/handoff/dots-cycle-671-joined-diagnostic-domain-replay.txt) · 4新宣言・4対照、前提14宣言も再監査。

## I-134 の固定前

二行全体を指定した宣言 `act flip:\n    our coin: () -> bool` と、別の元ファイルにある指定 body 窓を使い、外部の operation 表なしで双方の族名・操作名が一致する場合だけ受理する。計4か所の原本 UTF-8 窓を保存する。同じ族の別操作、別族の同名操作、非公開行や余分な署名は拒否。この狭い独立断片は宣言選出や全構文の完全性を含まない。 [検証ログ](https://github.com/momota1029/yulang/blob/ced75a07414cc69f7a0eb70edcbf074a1363f1e9/notes/handoff/dots-cycle-671-declared-operation-replay.txt) · 6宣言・8対照。

## 制限と次の一手

局所 Lean 4.35.0：新しく検証した宣言は `-j 1 --trust=0 -DwarningAsError=true`、公理は `propext`・`Classical.choice`・`Quot.sound` の範囲のみ。対象は固定旧 closure と限定した新モジュールであり、現行全 Lake や本番 Rust の検証ではない。公開パケット7件の全文を読み戻し、別出力の再実行ログがすべて一致した。再監査した旧宣言や重複を除く新規27宣言・実行対照66件（別途、4,708ソースの依存照合と16モジュールの旧証明差分）。旧 README の現行作業枝には、元入力用定理と固定リンクの補足がすでにあり、旧ソースや旧ファイルへの追加変更はしていない。

現行統合の[Core CI](https://github.com/momota1029/yulang/actions/runs/47583327097/job/145872554436) は旧と同じ整形チェック停止で、比較器の成果物なし。Cargo/rustcのある接続先は確保できず、実Rustの新観測なし。既存の比較依頼は重複しない。実 parser の同じ `ParsedFile` から root・子の実 extent・回復の完全な記録を取って、診断の非空側の取得条件へ結ぶ。最終判定の固定はそのあと。

差分：追加 46、既存変更は心拍1のみ。`work/dots-main` に限定。
