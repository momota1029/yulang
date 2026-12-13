# Yulang のスクリプト

リポジトリ直下で実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
target/debug/yulang run examples/09_optional_record_args.yu
target/debug/yulang run examples/playground/list-update.yu
target/debug/yulang run web/playground/examples/yulang2-button.yu
cargo test --locked -p yu-core --features syntax --test scripts
```

`run` は標準出力に書かれた内容を表示する。例えば既定引数の例では
`6`、`2`、`12`、`12` が順番に出る。入力に `-` を指定すると標準入力を読む。
`run --print-roots` でトップレベルの各式の結果も表示できる。
`check` は同じコード生成までを行い、ホストへの出力を実行しない。

## 移植元と照合

移植元は `yulang2-oracle`（`a58eefc31`）の `examples/` と
`web/playground/src/main.ts` の 19 例。公開例で REPL の表示に依存した箇所は
`say` を付けた。変換宣言の例は往復後の値 `7` を表示する。
playground のうち既にパーサーの検証対象になっていたソースは
[`web/playground/examples/`](../web/playground/examples/) から直接読み込む。
出力とエラーの照合は [scripts.rs](../crates/yu-core/tests/scripts.rs) にある。

## コンパイラの範囲

[スクリプトの入口](../crates/yu-core/src/effect/nominal/syntax/script.rs) は
閉じたプログラムを特殊化する。形の決まったタプル、リスト、レコードの各要素を
既存の単相化コンパイラに渡す。局所的な可変束縛は VM のスロットに置き、読み出しごとに
値を保存する。後の書き込みは保存済みの値に影響しない。

`if` は両腕を検査し、実行時に条件を判定する。
整数の範囲を渡した `for` は両端を一度だけ評価し、本体を繰り返し実行する。
`0..` のような開いた範囲は終了条件を持たない。
`last` と `sub` の `return` は対応するスコープの末尾へ移る。
`Script::run` の深さはスカラー関数の呼び出しに適用する。
コマンドでは `run --depth 200000` のように指定でき、既定値は 65,536。
末尾呼び出しではスタック上の領域を再利用し、論理上の深さは通常の呼び出しと
同じだけ消費する。
反復回数には上限を設けていないので、停止しない入力もある。

[§3c.3](../spec/03c-control.md#L51) の label のうち、束縛先が静的に決まる
`sub` と整数範囲の `for` に対応する。次の例では `'done.return` が両方の
ループを抜け、`say` が `(2, 1)` を表示する。

```yulang
say: sub 'done:
    for 'outer i in 1..5:
        for j in 1..5:
            if i == 1: next 'outer
            if j == 1: 'done.return (i, j)
    (0, 0)
```

`last`、`next`、`redo` はそれぞれループの終了、次の要素への移動、同じ要素での
本体の再実行を行う。label を値として持ち出すことはできる。
スコープを出た後で、持ち出した label の操作を呼び出すと静的エラーになる。
別の同名の label があっても操作の行き先は変わらない。

[§3c.5](../spec/03c-control.md#L126) の `case` では、腕の集合を一つの関数に
変換する。次の例の `'count.again` は、同じ集合に新しい引数を渡す。
`again 'count (n - 1)` とも書ける。再帰呼び出しが戻ってから加算し、55 を表示する。

```yulang
my total = case 'count 10:
    0 -> 0
    n -> n + 'count.again (n - 1)
say total
```

整数のリテラルと閉区間・片側の範囲、真偽値、名前、`_` を扱う。
ガードのない腕だけで網羅性を検査する。実行時はソースの順に照合し、
パターンが合ったときだけガードを評価する。整数パターンがあるときは
再帰呼び出しの引数にも整数を要求する。腕はスカラー式に限る。
外側の腕で束縛した値を内側の再帰関数に持ち込む処理は未対応。

外部の値を取り込まない単引数のスカラー関数では、再帰する関数群とその依存先を
通常の推論器に渡す。未使用の再帰関数もこの範囲では検査する。
たとえば次の二つの関数は一つの強連結成分になり、実行時に互いを呼び出す。

```yulang
my even n = if n == 0: true else: odd (n - 1)
my odd n = if n == 0: false else: even (n - 1)
say: even 10000
```

この経路は `my` で定義された名前の重複がない関数に限る。レコードや
コールバックの特殊化が必要な関数などは適用時に本体を展開する。
これらの未使用の関数や選択されなかったシンボルの `case` 腕、
一般の再帰、ユーザー定義の `Fold`、参照の脱出、一般の `labeled` とその暗黙変換、
`catch` の `again`、モジュール全体の検査には未対応。
[Lean の検証範囲](../lean/Fresh/Coverage.md) は別に記載している。
