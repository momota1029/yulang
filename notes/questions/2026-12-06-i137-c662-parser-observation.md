# I-137：監督役に、原本の末尾束縛を同じ構文木で照合してほしい

仕様の選択やユーザーへの質問ではない。I-54 の実機照合手順に沿う依頼。
固定する公開命題はまだない。Rust の実行結果が取得できるまで、I-137
の固定の周と I-134 の最終命題固定を遅らせる。その間、Lean の元バイト予測、
出典、旧正常経路、未読込不変性の検証は続けられる。

## 入力とコマンド

- Rust の source revision:
  [5000431825d0f1bb0aac32d4f765054f8a57eaa2](https://github.com/momota1029/yulang/tree/5000431825d0f1bb0aac32d4f765054f8a57eaa2)。
  work 側の `crates/` ではなく、統合版を使う。
- [C661 の独立監査原本写し](../design/i137-c661/fixtures.sha) と
  [C662 の追加対照](../design/i137-c662/fixtures/fixtures.sha)。
  ファイルパス、末尾 LF、UTF-8 の全バイトを manifest と照合する。
- [Owner662.rs](../design/i137-c662/parser-comparator/Owner662.rs) は
  同じ入力の `scan_header` → `parse_file` → `source_root` と
  `try_structural_recoveries` を読む。離れた呼出しの子を借りない。
  [run.sh](../design/i137-c662/parser-comparator/run.sh) は既存 Cargo
  キャッシュを使い、通常の checkout と環境を編集しない。

型検査・実行の終了コードと `rustc -Vv`、checked revision、stdout を
`notes/verification/` に置いてほしい。特に次の四点を確認したい。

1. 独立監査8原本と field/companion の二原本で一つの
   `Root -> BindingStatement -> BindingBody -> OperatorChain` に
   receiver / FieldTail / MlArgument がそろうか。引数の内部も見る。
   出た三つの半開バイト範囲、同じ direct-root ordinal を持つ回復、
   物理境界に触れる長さ0の回復を記録する。回復の射影エラーは
   「回復なし」扱いにしない。
2. 同じ + 宣言を先頭に置く版と最初の `mod` より後に置く版で、
   先行ヘッダー範囲、宣言数、effective `+` の有無を比較する。
   コメントを modifier 間に挟んだ版と、外部環境にだけ
   `+` を注入した版は別対照とする。C661 の後置換だけでは
   effective table の対照にならない。
3. 固定ドットの `.if` の読みと、同じ field に通常引数
   `if else` を置いた場合の回復を分ける。`render` を先行
   suffix 宣言した対照も記録（結果は予断しない）。
4. 一物理行に二つの束縛を並べた対照で、旧独立 probe の
   「同じ行に FieldTail と MlArgument がある」という条件が混ぜて
   いないか。UTF-8 リテラル内の ` ). ` を真の受け手末尾と誤認しないか。

アサーションが失敗しても無理に期待値を合わせない。失敗した実際の CST
親子・token byte range・recovery をそのまま読み戻してほしい。凍結済みの
Lean ファイル、Rust 実装、仕様、CI 定義の変更は要らない。
