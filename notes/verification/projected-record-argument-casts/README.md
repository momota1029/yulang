# 同じフィールドを繰り返し読む関数の引数変換

`my g p = (use_int p.x, p.x + 1)` で `use_int` が `int` を要求すると、二つの読みは同じ引数型の `x` を使う。呼び出し側で `uid → int` が見えていれば、`g {x:uid {raw:7}, y:2}` は匿名レコードの `x` を引数境界で変換し、`(8, 8)` を返す。元のレコードの `x` は `uid` のままでよい。余分なフィールドは拒否理由ではない（仕様 §4.3、§6.5）。

`my h p=(use_int p.a.x,p.a.x+1)` のような入れ子の読みでも、`a` が匿名レコードならその中の `x` に呼び出し位置の変換規則を適用する。入れ子になった各匿名レコードを独立に確認するため、例えば `p.a` 自体が構造体なら、その宣言のフィールド選択を維持する。

`my hold p=(use_int p.x,p.x+1,p)` は変換した後の引数を返す。例えば `my q=hold r` で `q.2.x` は `int` として読み、`r.x` は変換前の `uid` のままである。型検査では読みの要求が一つだけの通常の引数について、入力の形を選ぶポートと結果の由来を区別する。直接のスカラーフィールドを変換した結果は、元のレコードの同名フィールドを上書きし、要求されないフィールドはそのまま残す。名義構造体、変換のない入力、入れ子や省略可能なフィールドでは従来の由来を保つ。書き込みのある入力や複数の独立した要求をこの方法で新たに扱うことはしない。

型検査では匿名レコードと宣言された構造体を区別する。前者には呼び出し位置の変換規則を使う。後者は、読みを書いた位置で宣言されたフィールドが見えるかを従来どおり調べる。構造体全体を匿名レコードに変換する規則は追加しない。要求されたフィールドの欠落、変換規則の欠落、リストや参照の要素型の不一致も救済しない。

実行可能な検査（リポジトリ直下から）：

```sh
node notes/verification/projected-record-argument-casts/check.mjs cli /path/to/yuami
node notes/verification/projected-record-argument-casts/check.mjs playground .
```

後者はそのソースからビルドした Playground の Wasm を使う。同じ例を CLI の型検査・実行と Playground に渡し、成功時の出力、失敗時の型診断を比較する。呼び出し元での全体 import・名前指定 import・独自の変換、元の値と変換後の値、名目的な受け手、別名、恒等関数を通した引数を分けている。入れ子の深さ、同じ内側レコードと異なる内側レコードへの複数の読み、匿名レコードを返す分岐、各深さの名目的な受け手を追加している。Playground では直接の例と入れ子の例を編集し、拒否される編集と正しい編集の後で元に戻した結果も比較する。既存のネイティブ回帰テストは `script_casts::an_inferred_parameter_has_one_type_for_all_of_its_uses`。新規回帰は `script_casts::parametric::nested_record_reads_reopen_their_own_argument_boundaries`。

Lean 側では `Yulang.FieldInputs.Replay.check_iff` が読み取りの種類・可視性と受け手の適格性を、`Yulang.Casts.fields_exact` が与えた規則のもとで成分変換の判定と関係の一致を扱う。今回のコンパイラの遅延処理、その二つの合成、Rust と Lean の実装対応の新しい証明ではない。
