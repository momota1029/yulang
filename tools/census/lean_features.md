# 固定入力と Lean の式の対応

[統合推論の設計 §8](../../notes/design/2026-12-15-unified-inference.md) の対象と
各ファイルの隔たりを、Y3 の構文木を使って調べる。
[分類器](../../crates/yu-syntax/examples/census_features.rs) は型推論器・実行器・Lean を呼ばない。
**Rust の実装や入力ごとの推論結果に対する証明の有無は判定できない。**

## 再現

`CORPUS` に固定した計測ディレクトリの `corpus` を指定する。
構文解析のスタック予算はビルドによって消費量が変わるため、計測と同じ release を使う。

```sh
cargo run --release --locked --offline -p yu-syntax --example census_features -- "$CORPUS" > features.tsv
cargo test --locked --offline -p yu-syntax --example census_features
```

標準 prelude と testing の演算子ヘッダを読み、入力のヘッダとともに
`yu_syntax::parse_file` に渡す。入力ディレクトリ以下の通常の `.yu` ファイルを
名前順に再帰走査する。シンボリックリンクは辿らない。出力は UTF-8 の TSV。
ヘッダは `file`、`status`、`possible`、`gaps`。タグは重複を除き辞書順に
カンマで連結する。空集合は空欄。回数はタグを含むファイル数で数え、複数タグの合計を
ファイル数に使わない。同じ内容でも原文と整形版は別入力。

`file` は `corpus/` からの相対パスで、[measure.py](inference_time/measure.py)
が記録する `file` と一致する。時刻の JSON Lines と突き合わせる例を示す。

```python
import csv, json
with open("features.tsv", encoding="utf-8") as source:
    rows = list(csv.DictReader(source, delimiter="\t"))
by_path = {r["file"]: r for r in rows}
with open("times.jsonl", encoding="utf-8") as source:
    timings = [json.loads(line) for line in source]
assert len(rows) == len(by_path) == len(timings)
assert by_path.keys() == {r["file"] for r in timings}
for record in timings:
    record["lean_syntax"] = by_path[record["file"]]
```

## 判定の読み方

- `parse_error` は構造的回復、構文診断、その取得失敗または深さ超過。
  回復した部分木にもタグを残すが、対応件数からは外す。
- `gaps` は構文解析に成功し、この分類で一つ以上の未対応点が残る入力。
- `candidate` は上記の印が付かない入力。単純な束縛列と末尾の一式について
  形の対応を調べる候補に限る。例えば `my id x = x` に続く `id ((), ())`。
  名前解決、引数の段階、形の整合性、型付け、制約の充足性は別途必要であり、
  この分類では型エラーも候補になりうる。

[OperationalTyping.Expr](../../lean/Yulang/OperationalTyping.lean) は
既に形と変数の位置を与えた式で、値の形は atom、対、矢印。
[UnifiedInference.Block](../../lean/Yulang/UnifiedInference.lean) は
末尾の式と束縛列からなる。`infer_exact` は環境の対応の下で型判断と生成された
スキームの具体化を結び、`sound` は実行環境の対応と具体化の証拠から任意の深さの
`SafePrefix` を導く。CST からこの入力や証拠を作る手続きは検証していない。

| `possible` | 見つける構文と対応先 |
| --- | --- |
| `bind`, `letE` | 本体を持つ最上位の束縛とそれ以外の束縛。後者にはメソッド本体なども混じる |
| `lam`, `app`, `var` | ラムダ・関数ヘッダ、適用の構文、引数や最上位の束縛と同じ綴りの参照 |
| `lit`, `pair`, `fst`, `snd` | unit とリテラル、二要素の括弧、数値による射影。リテラルは同一の atom に消去した形に限る |
| `request`, `handler`, `resume_binder` | 同じファイルの act 名で始まるパス、catch、二つ以上のパターンがある腕。操作の解決や再開の実行は確かめない |
| `row` | 行注釈と CTy の行。保護・解除の境界は解決後の情報であり、ここでは推定しない |

## 未対応点

| `gaps` | 限界 |
| --- | --- |
| `syntax`, `fixture`, `other` | 構文回復、未展開の `{{name}}` 形、分類のない構文。行コメントや文字列中の識別子は参照に数えない |
| `no_tail`, `sequence`, `local_block`, `declaration_only` | 末尾の式がない、途中にも式がある、局所ブロック、右辺のない宣言。末尾に unit を補う仮定は置かない |
| `name`, `duplicate`, `path`, `module`, `forward`, `recursion` | 名前の解決、重複、パス、モジュール、後方の定義への参照、最上位の名前の依存環。再帰型や再帰行の処理があっても、再帰する実行の安全性は別の主張 |
| `primitive`, `arithmetic`, `comparison`, `operator`, `interpolation`, `abort` | 整数・真偽値・文字列などの区別と演算、文字列補間、強制終了 |
| `capture`, `row_annotation`, `act_signature`, `host`, `error` | 捕捉対象の決定、行の解決、操作の宣言と payload、ホスト、エラー。核の handler は単一キー、操作の引数と応答は同じ atom |
| `decision`, `guard`, `pattern`, `loop`, `label`, `do`, `with` | 分岐・腕の選択・パターン照合、ループとラベル、糖衣の展開 |
| `role`, `cast`, `field_or_method`, `method_definition`, `projection`, `call_lowering` | 辞書、変換、メソッドや field の選択、射影、括弧・コロン付き呼び出しの展開 |
| `record`, `record_or_block`, `list_or_index`, `struct`, `enum`, `variant`, `tuple_arity` | レコードやブロック、リストと添字、名目型、タグ、対の外のタプル |
| `type_declaration`, `annotation`, `rank`, `sigil`, `reference`, `assignment`, `rule`, `yumark` | 型宣言・注釈・全称型、接頭記号、参照・更新、規則と Yumark |

依存環は単純な引数による隠蔽を除いた構文上の候補。局所的な同名定義で過大に、
メソッド経由の依存や局所再帰で過小になりうる。`host` は標準の file、console、clock
のパスや `say` 等の綴りを検出する。別名や再公開を追わず、実際のホストへの到達は
判定しない。演算子も綴りで分類し、辞書や再定義の効果は追わない。
