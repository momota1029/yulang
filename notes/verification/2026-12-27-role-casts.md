# §6 の role、メソッド、構築時の変換（2026-12-27）

[前回の仕様照合](2026-12-26-spec-examples.md) で残った 15 件のうち、
[§6](../../spec/06-roles.md) の 7 件を対象にした。
比較元は `1f793d71f4`。同じ仕様書、同じ[検査の登録](../../tools/census/spec_cases/roles.py)、
同じ入出力の期待を両方の実行ファイルに渡した。新しい検査では 7 件の既知の失敗の印を外したので、
比較元の全章検査はその 7 件を `failed` として返す。

## 原文と文脈を補った検査

| 検査 | 件数 | 比較元で期待を満たした件数 | 修正後 |
| --- | ---: | ---: | ---: |
| §6 の原文がそのまま型検査に通る | 39 | 8 | 9 |
| §6 の文脈付きの検査 | 29 | 22 | 29 |
| 全章の原文がそのまま型検査に通る | 218 | 79 | 80 |
| 全章の文脈付きの検査 | 234 | 219 | 226 |

原文には意図的な誤り、記号だけの例、前提の定義を省いた例がある。
章内で定義を補い、例を分けた検査では、実行結果 151 件、検査と警告 43 件、
拒否理由 25 件、公開型 5 件、テストモジュール 2 件が期待に一致した。
[抽出と件数の数え方](../../tools/census/spec_examples.md) に従い、
単独の入出力の契約を置かなかった 19 ブロック（うち §6 は 15）を独立した検査の母数から外した。

| §6 の例 | 原文に加えた条件と確認したこと |
| --- | --- |
| §6.1 `Add` | 受け手、引数、結果の `'a` が同じ型を指す宣言が通る。 |
| §6.1 `Eq` | 省略記号を整数の比較で補い、宣言側で推論した `ne` を引き継ぐと `(1).ne 2` が `true` になる。 |
| §6.2 `impl Add int` | 先に §6.1 の宣言を置くと検査に通る。 |
| §6.2 `impl Index str int` | 同じく §6.1 の宣言を置き、`"がき"` の先頭の `char` を文字列に戻すと、基底文字と結合文字を保つ。 |
| §6.5 `box 'a → 'a` | 1 段と 2 段の取り出しで `1`、`2` をこの順に出す。 |
| §6.5 `'a → box 'a` | 具体化で型が大きくなる規則を宣言時に `InconsistentTypes` で拒否する。 |
| §6.5 `my ys: list user_id = xs` | 双方向の規則を前に置き、最初の要素の `raw` を読むと `1` になる。 |

残る 8 件は [§2](../../spec/02-declarations.md) の `.tap`、`with`、
`std::core::ops` の選択的な取り込み、[§4](../../spec/04-types.md) の `type list 'a`、
[§5](../../spec/05-effects.md) の制約付き操作、`act ... with`、二つの `helper` の例。
いずれもあらかじめ記録した理由と位置で失敗し、成功件数には含めていない。

## 構築位置、使用位置、辞書の検査

```yulang
struct user_id {raw:int}
cast(x:int): user_id = user_id {raw:x+10}
cast(x:user_id): int = x.raw
pub xs=[1]
my alias=xs
pub ys:list user_id=alias
my n:int=ys[0]
say n
```

`ys` の注釈だけを `list int` にすると出力は `11` から `1` に変わる。
`xs` の公開型の引数も `user_id` から `int` に変わる。
最初の格納に先立って、後の使用箇所から型を決める。構築済みの値を使用箇所で作り直すと、
別名側の格納形式と公開型が一致しない。

[増分検査](../../crates/yu-core/tests/script_incremental.rs) ではこの編集と修正を一つのセッションで行い、
毎回作り直した結果と照合した。誤った `list bool` に変更した時の診断も両方で一致した。
別のテストは `ne` の既定本体だけを変え、継承した `impl` が返す値の変化と、
`eq` が型に反する値を返した時の診断を検査した。

- [構築位置の検査](../../crates/yu-core/tests/script_casts/construction.rs)。
  今回のユーザー決定により、以前は拒否していた 5 種の未確定の構築と、
  要素が `user_id | int` の場合を実行して値を検査する。
  両方の枝が `list int` に届けば `[7, 1]` になる。変換できない枝を残した呼び出し、
  確定済みのリスト・再帰する木の型引数の変更、後から矛盾する要求は拒否する。
  元の式の副作用の順序、別名、空列、二段以上の入れ子、子の列、公開型を含む。
  局所関数の中の構築には、引数を格納する場合と外で束縛した変数を格納する場合を用いた。
  列全体から `int` への規則が存在しても、`list (list int)` で要求する内側の要素に
  変換が届くことも検査した。
- [再帰データを要素にする列](../../crates/yu-core/tests/script_rows/recursive_tags.rs)。
  `list (t int)` の要素で `t` の型引数を検査する。読み手を別の関数で包み直した場合、
  引数を一度も読まない場合、未使用の本体も含む。
  `struct twig 'a {value:'a,kids:list (twig 'a)}` では、比較元が
  `list (twig int)` を取る関数に真偽値の木を渡せた。
  構築位置の検査に、変換規則の有無によらずその呼び出しを拒否する例を加えた。
- [型引数を持つ規則](../../crates/yu-core/tests/script_casts/parametric.rs)。
  宣言時には、各宣言の入出力の変数を共有して、二つの規則を独立に具体化して重なるか検査する。
  使用時には直接変換を優先する。等しい大きさの型を行き来する閉路、同一規則の再利用、
  外側と内側のモジュールによる規則の違いを含む。
- [メソッドの引数と既定本体](../../crates/yu-core/tests/script_rows/method_arguments.rs)、
  [実装と添字](../../crates/yu-core/tests/script_rows/method_bodies.rs)、
  [文字列](../../crates/yu-core/tests/script_text.rs)。
  上書きした場合も宣言側の型と効果を守る。添字には §6.1 の `Index` 宣言を前置し、
  [標準の添字関数](../../lib/std/text/str.yu) とパーサが同じ非公開表現の `char` を使うことを調べた。
- [二つの実行経路](../../crates/yu-core/tests/cps_runtime/members.rs)。
  静的に確定する変換列では、引数と関数の結果のどちらに変換が入るかを区別する。
  呼び出しと構築の副作用を繰り返さない。

### 後続の使用箇所を調べる費用

型検査中の構築に期待型が不足したとき、同一モジュールで依存する宣言を順に調べる。
同じリンクの候補索引は最初に必要になった時だけ作る。使用箇所に矛盾があれば、
成功した範囲で型を決め、通常の検査が矛盾する箇所を診断する。
試作の比較では `my a0=[0]` と `my y0:list user_id=a0` から添字を変えて
64 組を並べた。構築の検査回数を一時的に数えると、後続の宣言をすべて調べる試作は
2,080 回、依存先を選んだ試作は 64 回だった。独立な組の検査回数だけを比べた。
長く依存する宣言の列や実行時間について同じ比率を主張しない。

## 再現と検証範囲

`3c73881b3b` までの本筋に載せた検査対象は `797361545b`。
比較元以降の本筋の変更は増分検査の宣言と参照に関するもの。
統合前後で文脈付き 234 件の入力、期待に対する判定、出力が一致した。

### CLI と固定入力

作業ツリーから分けたビルド先を使い、開発用とテスト用のデバッグ情報を無効にした。
`CLI` には比較する各ビルドの実行ファイルの絶対パスを指定する。
章別の `--strict` は修正後に使った。検査器自身の単体テストは 10 件成功した。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo build --locked -j2 -p yu-core --features syntax --bin yulang
(cd tools/census && python3 -B -m unittest test_spec_examples)
python3 -B tools/census/spec_examples.py --bin "$CLI" --timeout 90 --json "$RUN/all.json"
python3 -B tools/census/spec_examples.py --chapter 06 --strict --bin "$CLI" --timeout 90 --json "$RUN/roles.json"
```

[固定入力の手順](../../tools/census/runs.md)では、`301c0cfdf` の原稿を用意し、
各ビルドで別の出力先を使った。抽出した 610 件はパスと内容が同一だった。
出力先の絶対パスをそろえて `results.json` の各項目を比べると、
`spec/06-roles__L8.yu` が `Unsupported(TypeExpression)` から成功に変わり、
残る 609 件は同じだった。成功は 318 件から 319 件になった。
この集合には仕様書の抜粋、旧版の例、拒否例もある。照合できるのは各入力の最初の診断まで。

```sh
git archive 301c0cfdf spec web/playground/examples tests/yulang | tar -x -C "$ROOT"
YULANG_CACHE=off YULANG_OFFLINE=1 YULANG_LIB_DIR="$ROOT/registry" \
  python3 -B tools/census/check_types_census.py --migrated --source-root "$ROOT" --bin "$CLI" "$OUT"
```

### Rust と実行経路

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace -j2`
が成功した。既存の `typeset/tex_symbols.rs` の `letter` の未使用警告がある。
`syntax` は順に 2,096 件、58 件、80 件成功、失敗 0 件。
既定で無効な計測を 1 件と 13 件除いた。ライブラリの単体テストは下記の範囲に絞った。

```sh
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast \
  --test script_rows --test script_casts --test script_text --test script_rule \
  --test script_modules --test script_nested_columns --test script_aliases \
  --test script_arrays --test index_library --test cps_runtime --test cli_cps \
  --test cli_input -- --test-threads=1
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast \
  --test script_incremental --test editor --test editor_members -- --test-threads=1
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast --lib -- \
  --test-threads=1 script::attached:: script::rows::incremental:: \
  script::rows::source::handler::roles:: script::rows::graph::casts:: script::casts::
cargo build --locked -j2 -p yu-core --features cps-experiment --bin yulang
cargo test --locked -j2 -p yu-core --features cps-experiment --no-fail-fast \
  --test cli_cps --test cps_runtime -- --test-threads=1
cargo test --locked -j2 -p yu-core --features cps-experiment --no-fail-fast --lib -- \
  --test-threads=1 cps::program::image::tests::
```

`cps-experiment` は CLI と実行器で 563 件、保存形式で 5 件成功した。
機能指定の異なる検査には重複があるため、上の成功数には加えていない。

```yulang
struct user_id {raw:int}
cast(x:user_id): int = x.raw
my f b = if b: user_id {raw:7} else: 1
my xs = [f true, f false]
my alias = xs
my ys:list int = alias
say ys
```

通常の `run` と `run --host mock-server` はどちらも `[7, 1]` を出力する。
`run --print-roots`、`run`、`run --experimental-cps` の比較には計 14 例を使った。
前の二つでは追加の根の表示を除き、すべての出力が一致した。
既定本体、文字列の添字、変換の連鎖、後の使用から決まる要素型、初期化の順序などの
11 例は、実験経路を強制しても同じ出力になった。
上例を含む 3 例は関数の結果の枝によって適用する変換が異なる。
実験経路は一つの式に一つの変換列を記録するため、強制時は
`outside the experimental CPS subset` で出力前に停止した。
通常実行ではこの制約を呼び出し元に課さない。

### 核

`lean/` で `lake build --wfail`（2,730 ジョブ）と
`lake env lean --trust=0 Audit.lean` が成功した。
公理の許可リストは Yulang 150,153 宣言、SpecExamples 41 宣言で通過した。
[Lean CI](../../.github/workflows/lean.yml) の 24 本を
`lake env lean --trust=0 --run` で実行した。

[ParametricCastRules](../../lean/Yulang/ParametricCastRules.lean) で
`uniqueDirect_iff` は妥当な規則の列について、具体化した直接変換の重複がないことと、
同一の変換元と変換先で成功する位置が一意であることの同値を示す。
公理は `propext`、`Quot.sound`。
`Rule.overlaps_ground_iff` と
[具体化した重複の例](../../lean/Yulang/ParametricCastExamples.lean)の
`Examples.specialized_unbox_overlaps` は上記に加えて `Classical.choice` を使う。

[核との対応の記録](../design/2026-12-15-unified-inference.md)に、
既定本体、辞書、格納、構築時の変換の前提を記した。
Rust の単一化、後続の使用箇所の抽出、型推論、生成した命令全体が
この核と一致することは未証明。再帰的に相互参照する既定本体や任意個の引数を持つ
既定メソッドの一般的な推論、すべての型構成子の組み合わせもこの検証には含めていない。

## 追試　公開リファレンスと検査済みコードの再利用

`d9ef6bc31a` の [Pages の検査](https://github.com/momota1029/yulang/actions/runs/52024864274)
で `ref` の説明が空になっていた。`char` の追加で、元の文書コメントの直後に続く宣言が変わったためである。
`ref` の直前に説明を戻し、`char`、`char` の `to_string`、`index_raw` に
日英の説明を付けた。生成後の両言語で4項目を検査する。

```sh
cargo test --locked -p yu-syntax --example reference_index
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast \
  --test script_text --test script_rule --test index_library -- --test-threads=1
npm ci --no-audit --no-fund --prefer-offline --prefix web/docs
npm --prefix web run build:docs
```

抽出器のテスト3件、文字列、パーサと添字のテスト91件が成功した。
日英とも30ページ、検索対象181節、5,742宣言の生成と照合が成功した。
`e` と結合文字 U+0301 に続いて `x` が来る文字列で、`index_raw` の0番を
`to_string` で戻した結果のバイト列は `65 cc 81` だった。

別の追試では上の `pub xs=[1]` の例に `use std::stats::*` と
`say: mean [1.0,3.0]` を加え、専用の `XDG_CACHE_HOME` で同じファイルを繰り返し実行した。
`ys` の注釈を `list user_id`、`list int`、`list bool`、`list user_id` の順に編集した。
成功時の先頭の出力は順に `11`、`1`、`11` で、平均は各回 `2.0` だった。
`list bool` は出力前に拒否された。各版で保存を無効にした場合と通常の初回・再実行の
終了状態、標準出力、標準エラーが一致した。
初回の後で保存ファイルの更新時刻を過去に設定し、再実行でもその時刻が保たれることを確認した。
枝ごとに異なる変換を選ぶ `[7, 1]` の例ではファイルは作られなかった。

## 追試　連結の別の入力から決まる要素型

```yulang
struct user_id {raw:int}
cast(x:int): user_id = user_id {raw:x+10}
cast(x:user_id): int = x.raw
my a=[1]
my b=[2]
my c=[3]
my ab=a+b
my bc=b+c
my refx=c
my expected:list user_id=refx
say (a[0].raw,b[0].raw,c[0].raw,ab[1].raw,bc[1].raw)
```

[§6.5](../../spec/06-roles.md) により `a+b` と `b+c` はそれぞれ左右と結果の
要素型を共有する。`a`、`b`、`c` の宣言順を入れ替えた 6 通りで、
`refx` の右辺を `a`、`b`、`c`、`ab`、`bc` の 5 通りに替えた。
通常の `run` で `(11, 12, 13, 12, 13)` を出力したのは
修正前の `797361545b` で 14 件、修正後で全 30 件。
修正後は `run --experimental-cps` でも全 30 件が一致した。

最初の索引は `a` の読み手 `ab` から別の入力 `b` を得ても、
`b` の読み手 `bc` をそこから探さなかった。後の入力の使用へもたどるようにした。
候補の探索は一回の照会で到達する各宣言を一度だけ処理し、各宣言の入出力の辺を調べる。
到達した宣言をソース順に並べて仮の検査に渡す。
一つの式で多くの宣言を一緒に読むと、別の照会でも同じ範囲を検査することがある。

[増分検査](../../crates/yu-core/tests/script_incremental.rs) では `a+b` だけを
`(a,b)` に替え、`b` への要求が `a` に伝わらなくなることも調べた。
編集前、編集後、復元後に `a[0]` を `int` で読むと順に `11`、`1`、`11` が得られ、
公開型と出力はそのつど一括検査に一致した。
上記の章別と全章の検査も再実行し、一時ディレクトリ名をそろえると修正前と判定、
出力、診断が一致した。

```sh
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast \
  --test script_casts --test script_incremental --test script_modules --test script_arrays \
  --test script_nested_columns -- --test-threads=1
cargo test --locked -j2 -p yu-core --features syntax --no-fail-fast \
  --test script_rows --test script_lists --test script_list_ports --test script_list_view \
  --test script_order --test script_shape_diagnostics --test editor --test editor_members \
  -- --test-threads=1
```

順に 324 件、1,188 件成功。既定で無効な計測 1 件を除いた。`cargo fmt --check`、
`cargo xtask check-graph`、`cargo check --locked --workspace -j2` も成功した。
