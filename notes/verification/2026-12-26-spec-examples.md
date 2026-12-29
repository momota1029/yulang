# 仕様書の例を原文から照合する（2026-12-26 開始）

[検査方法と追加手順](../../tools/census/spec_examples.md)。
比較元は `fbefe325d2`。両方の実行ファイルに、この変更後の同一の仕様書と
同じ章別の期待を使った。原文をそのまま型検査した後、各例の成立条件を補って
本文の主張を検査した。成功すべき例が実行できない場合と、
拒否すべき例が誤って受理された場合を、いずれも不一致に数えた。

## 結果

| 対象 | 入力数 | 比較元 | 修正後 |
| --- | ---: | ---: | ---: |
| 原文をそのまま `check --types-full` に渡して通ったブロック | 218 | 76 | 79 |
| 文脈を含めて期待を満たした検査 | 234 | 199 | 219 |
| うち実行時の出力・ルート値が一致 | 155 | 134 | 147 |
| うち検査に通ること、指定した警告などが一致 | 47 | 41 | 41 |
| うち拒否理由と指定した箇所が一致 | 25 | 18 | 24 |
| うち公開型の照合を主目的とする検査 | 5 | 4 | 5 |
| うち test module の実行結果が一致 | 2 | 2 | 2 |

原文は `yulang` 194、`yu` 2、`yumark` 4、Yumark の章の `text` 18。
19 ブロックは制約の模式例や prelude の抜粋などで、独立の期待を置かなかった。
理由は各登録の `note` に残した。残る 199 ブロックから 234 件を作った。
51 件では検査する入力が原文と同じで、183 件では定義や入力、補助ファイルを加えるか、
複数の主張を切り分けた。出力と同時に指定した公開型も一件として数える。

原文では 5 件が新たに通り、2 件が新たに拒否された。拒否されたのは
[重複したタグの注釈と `keep :ready`](../../spec/04-types.md) の二例で、
いずれもエラーが正しい。文脈付きでは 20 件の不一致が解消した。
残る 15 件は `gap` として別に集計し、成功には含めていない。
この集計はコードブロックの調査であり、本文にだけある要件や形式証明の完了率を表さない。

| 章 | 原文ブロック | 単独の期待なし | 期待を満たした件数の変化 | 検査数 |
| --- | ---: | ---: | ---: | ---: |
| [1 字句](../../spec/01-lexical.md) | 9 | 1 | 9 → 10 | 10 |
| [2 宣言](../../spec/02-declarations.md) | 22 | 0 | 26 → 27 | 30 |
| [3 式](../../spec/03-expressions.md) | 23 | 1 | 28 → 29 | 29 |
| [3b パターン](../../spec/03b-patterns.md) | 14 | 0 | 12 → 17 | 17 |
| [3c 制御](../../spec/03c-control.md) | 15 | 0 | 16 → 17 | 17 |
| [4 型](../../spec/04-types.md) | 27 | 1 | 22 → 29 | 30 |
| [4b 配列](../../spec/04b-arrays.md) | 4 | 0 | 4 → 4 | 4 |
| [5 効果](../../spec/05-effects.md) | 15 | 0 | 12 → 12 | 16 |
| [6 role・method・cast](../../spec/06-roles.md) | 39 | 15 | 18 → 22 | 29 |
| [7 表示](../../spec/07-display.md) | 4 | 0 | 4 → 4 | 4 |
| [8 標準ライブラリ](../../spec/08-errors-std.md) | 6 | 0 | 6 → 6 | 6 |
| [9 パーサ](../../spec/09-parser-dsl.md) | 5 | 0 | 5 → 5 | 5 |
| [落とし穴](../../spec/traps.md) | 5 | 1 | 6 → 6 | 6 |
| [Yumark](../../spec/yumark.md) | 30 | 0 | 31 → 31 | 31 |

## 何が直ったか

- [字句](../../spec/01-lexical.md)と[式](../../spec/03-expressions.md)。
  局所の nullfix 演算子をより長い識別子から区別した。
  三つ以上の引用符で囲った文字列は、元の位置を保って字下げを取り除いてから
  補間する。空白だけの行、浅すぎる行、閉じの字下げが 0 の一行も検査した。
- [宣言](../../spec/02-declarations.md)と[パターン](../../spec/03b-patterns.md)。
  関数を保持する列への添字アクセスで、後で初期化する値を読んだ場合の診断を復元した。
  括弧で囲んだ反駁可能な分割代入を退け、同名の関数宣言を区別した。
  構成子の中の or パターンについて、左右の束縛と一度だけのガード評価を検査した。
- [制御](../../spec/03c-control.md)と[メソッド](../../spec/06-roles.md)。
  `&a::run` から引数名の違うラムダや名前付き関数へ参照を渡せる。
  `&n.get` は参照を保持し、`()` を渡した時点で読み出す。未呼び出しの関数にも
  メソッド選択の結果を残した。ハンドラ自体の持ち出しはこの例に含めていない。
- [型](../../spec/04-types.md)と[表示](../../spec/07-display.md)。
  閉じたタグ集合の両表記、引数の省略、空集合、注釈の重複と分岐からの合流、
  最後の腕の残余を検査した。未使用関数、公開型、エディタの増分検査も対象にした。
  タグが運ぶ関数の効果は、受け取る引数と実際に選んだタグに従う。
  数値の変換、以前の境界で受けた保護、列の添字と `map` の違いを
  [従来の実行器](../../crates/yu-core/tests/script_rows/tagged_callbacks.rs)と
  [CPS](../../crates/yu-core/tests/cps_runtime/patterns.rs)で照合した。

## 残る 15 件

下表は検査単位で数えた最初の不一致である。同じ宣言で止まる検査が複数あり、
独立な原因が 15 個あるとは限らない。いずれも実行前の `check` で観測した。

| 仕様 | 件数 | 観測した箇所 |
| --- | ---: | --- |
| §2.1 / §2.2 / §2.4 | 3 | トップレベルの `our x.tap` で `Unsupported(PatternFieldTail)`。構造体のフィールドの後で字下げを戻して書いた `with` と `use std::core::ops::{(+), (-)}` の `std` が未解決 |
| §4.6 | 1 | 名前だけを宣言する `type list 'a` で `Unsupported(TypeDeclaration)`。後続の `type ref 'e 'a with:` には到達しない |
| §5.1 / §5.6 | 4 | 操作の `where 'b: Display`、効果族のコピーに付けた `with:`、コピー元の非公開の値と関数。後者二件は元の定義で停止し、操作の束縛先をまだ比較できない |
| §6.1 / §6.2 | 4 | `role Add 'a`、既定メソッドを持つ `Eq`、`impl Add int` の前提の宣言で `Unsupported(TypeExpression)`。別の `impl Index str int` は `str` が未解決 |
| §6.5 | 3 | 型引数を持つ `box` の縮小と拡大がともに型変数で停止。後者は拒否理由が異なる。リストの構築位置までさかのぼる要素の変換も `my ys: list user_id = xs` で失敗 |

### 本文と周辺の例で追う点

- §2.1 の `fs = [h]` と `fs = [id, h]` は後の `late` を指して拒否する。
  `h` が同じモジュールにあるだけで `fs = [id]` の場合や、
  `my hold f = 42` に `h` を渡すだけの場合は通る。
  関数の本体を広く数える本文の規則をこの検査だけでは担保できない。
- 閉じた集合と部分的に被覆された引数を区別する。一般の開いた行の残余や
  型別名を介した任意の組み合わせ、関数を格納した多重の列は未完了。
  例えば `:val (list int)` では一つの型を括弧で渡す。
  別々に書いた複数の引数を途中まで読んで残りを捨てる動作はやめた。
- タグの**型**の表示と、`say` や `--print-roots` による**値**の表示は別に扱う。
  後者の表記をこの集計から決定しない。

## 過去の固定入力との比較

[固定した原稿](../../tools/census/runs.md)の 610 件について、
`301c0cfdf` の同じ原稿に両方の CLI で `check --types-full` を実行した。
通過は 316 → 318、エラーは 294 → 292。成功からエラーに変わった入力はなく、
標準出力は全件で同じだった。診断の有無か原因が変わった 6 件はすべて旧仕様書の抜粋だった。

| 固定入力の章・行 | 比較元 | 修正後 |
| --- | --- | --- |
| 1 行132 | `Unsupported(OperatorHeader)` | `Unknown("n")`。演算子の先に進み、省かれた定義を参照 |
| 2 行66 | `InconsistentTypes` | `BeforeInitialization("late")` |
| 3 行48 | `Unsupported(StringLiteral)` | 成功 |
| 3b 行135 | `Unknown("some_point")` | `RefutableParameter`。右辺の解決より先に反駁可能な束縛を検出 |
| 3c 行165 | `Unknown("$a")` | 成功 |
| 6 行321 | `Unknown("get")` | `InconsistentTypes`。`&n.get` は通り、後の `&n.add 1` で拒否 |

再現には、現在の作業ツリーと別に空の `ROOT` を用意し、`CLI` と出力先 `OUT` を実行ごとに指定する。

```sh
git archive 301c0cfdf spec web/playground/examples tests/yulang | tar -x -C "$ROOT"
YULANG_CACHE=off YULANG_OFFLINE=1 YULANG_LIB_DIR="$ROOT/registry" \
  python3 -B tools/census/check_types_census.py --migrated --source-root "$ROOT" --bin "$CLI" "$OUT"
```

## 核と実装の境界

[閉じたタグ集合](../../lean/Yulang/VariantsClosed.lean)では、
同じ内部ラベルと自分自身以下の効果行を使い、タグ名の重複がない解決済みの二つの有限行を比べた。
構造的部分型との同値、空集合への出入り、完全に処理したタグの除去による順序の保存、
残りが空になる条件を扱う。どの腕が引数を全域被覆するかは前提として渡す。
パーサから制約を作る過程、Rust の解法と実行器との対応はこの結果の範囲外である。

`lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` を実行した。
`Yulang.Variants.Merged.Closed` の `encode_subtype_iff`、`empty_subtype`、
`into_empty_iff`、`residual_mono` は `propext` と `Quot.sound` に依存し、
`residual_into_empty_iff` はさらに `Classical.choice` に依存する。

## ローカルの検証

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` が成功した。
`python3 -B -m unittest discover -s tools/census` は 18 件成功。
仕様の照合は[実行方法](../../tools/census/spec_examples.md)のとおり。
通常の終了コードが 0 でも、既知の不一致 15 件は残る。

`syntax` の関連 21 スイートは 2,266 件成功、0 件失敗。
既定で無効の `script_incremental` の計測 `paired_edits` 1 件を除いた。
`cps-experiment` で CLI と実行器は 553 件、保存形式は 5 件成功した。
異なる機能指定で同じテストを含むため、実行数は合算していない。

```sh
cargo test --locked -j 1 -p yu-core --features syntax --no-fail-fast \
  --test script_patterns --test script_choice --test script_rows \
  --test script_rule --test script_modules --test cli_input \
  --test script_reference_annotations --test script_surface --test script_incremental \
  --test script_escape --test script_fair --test script_lists \
  --test script_order --test script_spacing --test editor \
  --test script_casts --test cli_cps --test cps_runtime \
  --test script_resumed_hygiene --test script_aliases --test script_shape_diagnostics \
  -- --test-threads=1
cargo test --locked -j 1 -p yu-core --features cps-experiment \
  --test cps_runtime --test cli_cps -- --test-threads=1
cargo test --locked -j 1 -p yu-core --features cps-experiment \
  --lib cps::program::image::tests:: -- --test-threads=1
```

## 追試　レコードの中のタグ（2026-12-27）

最初の反映 `f3787810de` の後に、型を入れる位置を変えて調べた。
たとえば次の二行目は、`accept` に渡せない値を受け取る。呼び出しが実行されなくても
`check` で拒否する必要がある。最初の版は両方の公開型を `…` と表示し、受理していた。

```yulang
pub accept(x: {tags: :{}}) = x
pub forward(x: {tags: :ready}) = accept x
```

[追加の回帰テスト](../../crates/yu-core/tests/script_rows/symbols.rs)では、
`:ready`、`:id int`、`:flag bool` の部分集合から受け手と渡し手を独立に選んだ。
波括弧の表記と縦線の表記を入れ替えて試した。空集合の綴りはどちらでも `:{}` を用いた。
各位置で 8 × 8 × 2 回、合計 640 回の検査である。

| 検査位置 | 受理条件 | 受理 | 拒否 |
| --- | --- | ---: | ---: |
| 直接、外側のタグの引数、組の要素、レコードのフィールド | 渡し手の集合が受け手の集合に含まれる | 各54 | 各74 |
| 既に要素型が決まったリスト | [§6.5](../../spec/06-roles.md) の不変性により両集合が等しい | 16 | 112 |

受理した各例で公開型が二つとも表示でき、拒否した各例で `InconsistentTypes` になることを確認した。
修正前はレコードで拒否すべき 74 回がすべて受理されていた。
フィールドが省略可能なときは、不在の値を補うためにタグを作らない。
タグに同名の型変数が現れる場合は、外側の関数の引数と共有する。

[レコードの別名](../../crates/yu-core/tests/script_aliases.rs)を通した場合も
宣言元のスコープで型を解決した。型引数のないレコード別名で確認した範囲である。
モジュールをまたぐ型別名は、既存の `Link::value_stream` が対象から外すので、
[通常の実行選択](../../crates/yu-core/tests/cps_runtime/fields.rs)で出力を検査した。
単一のソースの別名は [CPS との比較](../../crates/yu-core/tests/cps_runtime/patterns.rs)にも含めた。
レコードと組の別々の位置に同じタグを置いた場合に、関数の許可が混ざらないことも検査した。

`369d495e48` に追加修正を載せ直した `98e7e7754b` でも、仕様の照合は 219 件一致、
既知の不一致 15 件だった。`--chapter 04 --strict` では 04 と 04b の計 34 件のうち、
§4.6 の名義型宣言 1 件を報告して終了コード 1 になった。過去の固定 610 件は
`f3787810de` と通否・主診断・出力がすべて一致した。
上記と同じローカルの検証で、`syntax` の 21 スイートは 2,279 件成功
（計測 1 件は対象外）、`cps-experiment` の CLI と実行器は 558 件、保存形式は 5 件成功した。
640 通りの照合は 1 本のテスト内で行い、これらの数に 640 を加えていない。
