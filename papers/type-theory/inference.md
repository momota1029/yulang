# 『Yulang は何を推論するのか』の再現手順と根拠

[日本語 PDF](yulang-inference-ja.pdf) · [Yumark 原稿](inference-ja.yu) · [比較実験](check_inference.py) · [Lean 証明](Twice.lean)

## 比較の読み方

対象は [Yulang 0.2.0-preview の `f9a739a794`](https://github.com/momota1029/yulang/tree/f9a739a794484df19a510b9877ce399a5becd923)
と [Koka 3.2.9](https://github.com/koka-lang/koka/releases/tag/v3.2.9)。
掲載した版の Yulang に本稿と作例を追加した。固定したコミットだけを取得する場合は、本稿を含む `papers/type-theory/` を同じ場所に置く。
処理系の観測、仕様での扱い、核の定理を区別する。以下のページ番号は表紙の次から数える。

- 1～4ページは、注釈なしで定義した `twice` に、同じ定数関数と文字列の初期値を渡す。
  Koka の成功版はコールバックに明示的な全称量化を置いた別の関数 `poly` を使う。
  4ページの命題は、入出力を共通型にそろえ、さらに部分型による拡大も認めた比較モデルについてのもの。
  Koka の型システム全体をモデル化していない。
- 8～10ページは内外のどちらのハンドラーが答えるかを揃える。
  両言語では計算を引数に渡す方法が違う。Koka 側は引数なしの関数と `mask` を使う。
- 11～12ページは書き込みを捨てる場合と保存する場合を比べる。
  Koka 側でも型引数を二つに分けると、同じ本体で入力型の差が出る。
  共有の意味を型引数一つの宣言に込めたい場合は、Koka の一引数版にも意義がある。
- 14～17ページはそれぞれ前提の異なる核を扱う。18ページは最初の式に戻り、呼び出し回数と分岐を変える。
  掲載した成功例は記述量の最小性や言語全体の表現力の順序を保証しない。

## 推論型と実行を照合する

リポジトリのルートから実行する。PDF には [Yumark 用の書体](README.md#yumark-で-pdf-を組む) が必要となる。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
export YULANG="$PWD/target/release/yulang"
cd papers/type-theory
python3 press.py inference
python3 check_inference.py --koka
```

Python 3 の標準ライブラリーと、検査スクリプトに同梱した [check.py](check.py) を使う。
`--koka` には `koka` とその C バックエンド用のビルド環境が必要になる。
`KOKA` で実行ファイルの場所を指定できる。引数を省くと Yulang だけを検査する。
Koka の照合には Linux x86-64 用の公式配布版を使った。
スクリプトは Koka のファイルとビルド先を一時ディレクトリーに作る。

| ページ | ソース | 照合する観測 |
| --- | --- | --- |
| 1～4、7 | [twice.yu](examples/twice.yu)、[twicecase.kk](examples/twicecase.kk) | Yulang は `mixed: () -> int`。Koka で `poly(zero,"seed")` を `twice(zero,"seed")` に戻すと文字列と整数が衝突する。Yulang も `width: str -> int` の二重適用は拒む。 |
| 5 | [step.yu](examples/step.yu) | `Add`、`Display` と出力行が残る。実行すると 3、4、5 が順に出る。`demo().label` は拒否される。 |
| 8～10 | [routing.yu](examples/routing.yu)、[route.kk](examples/route.kk) | 計算の行を高階関数の入力と出力にどう記録するかを調べる。外側が答えると 9、内側なら 0。 |
| 11～12 | [sharing.yu](examples/sharing.yu)、[storagecase.kk](examples/storagecase.kk)、[splitcase.kk](examples/splitcase.kk) | Yulang で文字列を書き捨てると 1。読み返す場合、整数 42 は通り、文字列は拒否。Koka の二引数版も同じ。一引数版は書き捨てにも整数が要る。 |
| 13 | [siblings.yu](examples/siblings.yu) | `on_get` と `on_peek` の表示は同じ。`hit` は行が空で、`miss` は `box` が残る。実行時は残った操作を外で扱う。 |
| 16 | [partial.yu](examples/partial.yu) | `keep 1` を `keep (0+1)` に置き換えると、二つの使用箇所が要求する型が衝突する。 |
| 18 | [skip.yu](examples/skip.yu) | `thrice` は `twice` と同じ型。`run_some` の結果は `int \| str`。`run_some true` を整数と明記すると失敗する。 |

19ページの問いでは `else: x` を `else: f x` に変える。一度の適用も二度の適用も返すのは `f` の出力だけなので、
`run_some: bool -> int` になる。スクリプトはこの変更後の型と、三つの出力がすべて 0 になることも検査する。

拒否例は検査中にメモリー上で組み立てる。掲載したプログラムを直接実行すると、成功する側の結果が得られる。
Koka の型出力には `--showtypesigs` を使う。拒否例は `-l` で検査し、型不一致と、推論された型・要求された型の組を照合する。

## Lean で検査する範囲

リポジトリの `lean/` で実行する。依存モジュールをビルドしてから、証明と参照定理の依存公理を一緒に調べる。

```sh
lake build --wfail Fresh.EffectState Fresh.IntervalLetSolver \
  Yulang.CyclicRows Yulang.RowTransportNormalForm Yulang.Certified \
  Yulang.InfiniteOperationalCorrespondence Yulang.RecursiveRowGraph Yulang.StructuralDecisions
lake env lean --trust=0 ../papers/type-theory/Twice.lean
```

### 開いた式と制約生成器

[Twice.lean](Twice.lean) で、変数位置 0 を `x`、1 を `f` とする。
[構造的部分型](../../lean/Yulang/StructuralBase.lean)と
[集合としての符号付き行](../../lean/Yulang/InfiniteOperationalCorrespondence.lean)を組み合わせたモデルで、
`x` の計算型を X、取り出すときの行が空の `f` の型を D → B とする。R は全体の結果に対する要求。
下の P は `X ⊑ D ∧ B ⊑ D ∧ B ⊑ R` を表す。純粋な断片ではこの順序を値の部分型順序に限る。

| 定理 | 量化と結論 |
| --- | --- |
| `Twice.typing` | 任意の境界数、操作キーの型、X、D、B、R で、開いた本体 `f (f x)` への宣言的な型付けと P が同値。 |
| `Twice.exact_constraints` | 同じ範囲で、実際の [RecursiveEffects.principal](../../lean/Yulang/RecursiveEffects.lean) が生成したスキームの充足と P が同値。 |
| `Twice.shared_iff` | 純粋な場合、`∃ T. X ≤ T ∧ T ≤ D ∧ B ≤ T ∧ T ≤ R` と、生成されたスキームの充足かつ `X ≤ R` が同値。 |
| `Twice.separation` | X が文字列、D が最上位型、B と R が整数なら生成制約は充足し共通型は存在しない。D を文字列にすると生成制約も充足しない。 |
| `Twice.repeated` | 任意の自然数 k に対し、同じ `f` を 2 + k 回適用した本体からの生成制約も P と同値。 |
| `Twice.optional` | 同じ環境で空行の真偽値に型付けできる任意の条件式を使い、2 + k 回の適用か `x` を返す分岐を作る。その生成制約は反復の制約と `X ⊑ R` の論理積に等しい。 |

ソースの変数解決と `f` の矢印の形は与えた。核における制約の消去から、ソースの一般化、表示の簡約、
Rust でのコンパイルまでがすべて同じ関係を保つとは結論していない。

### 引用した定理と依存公理

以下の表は上のコマンドによる `#print axioms` の結果をまとめたもの。
[全体監査](../../lean/Audit.lean)や [Fresh の全体検査](../../lean/Fresh/check.sh) は別の検査である。

| 対象 | 依存公理 |
| --- | --- |
| 上記の `Twice` の 6 定理 | `propext`、`Quot.sound` |
| [StructuralBase.union_is_join](../../lean/Yulang/StructuralBase.lean)、[RowTransportNormalForm.Examples.roundtrip_rejects_debt](../../lean/Yulang/RowTransportNormalForm.lean) | `propext` |
| [RecursiveEffects](../../lean/Yulang/RecursiveEffects.lean) の `principal_exact`、`principal_most_general` | `propext`、`Quot.sound` |
| [Effect.Parameter](../../lean/Fresh/EffectState.lean) の `state_interval`、`endpoints_exact` | `propext`、`Quot.sound` |
| [RecursiveRows](../../lean/Yulang/RecursiveRows.lean) の `least_principal`、`derives_iff_forced`、`upper_constraints_exact` | なし |
| [RecursiveRows.Examples.growing_has_no_finite_model](../../lean/Yulang/RecursiveRows.lean)、[RecursiveRowGraph.reachable_iff_derives](../../lean/Yulang/RecursiveRowGraph.lean)、[RowTransportNormalForm.execution_normal_form](../../lean/Yulang/RowTransportNormalForm.lean) | `propext`、`Quot.sound` |
| [CyclicRows.SeededCycle](../../lean/Yulang/CyclicRows.lean) の `solve_exact`、`check_exact`、`solution_least` | `propext`、`Classical.choice`、`Quot.sound` |
| [Interval.LetPoly](../../lean/Fresh/IntervalLetSolver.lean) の `principal`、`rejection`、`query_exact` | `propext`、`Quot.sound` |
| [UnifiedInference.Certified.verified](../../lean/Yulang/Certified.lean) | `propext`、`Classical.choice`、`Quot.sound` |

[操作の型区間](../../spec/05-effects.md)に関する `Fresh` の定理は、指定した中心に値を格納して読み出すときの条件を扱う。
[値制限](../../spec/04-types.md)の章で引用する `LetPoly` は、有限木の型、非再帰の純粋な式、値として変数・リテラル・ラムダを扱う。
[行の理論](../../spec/10-inference-core.md)で `RecursiveRows` の最小解は正の下界規則を対象とし、追加する上界は未知行の代入によらない集合に限る。
`SeededCycle` の所属判定が扱うのは初期経路と反復経路が一つずつの問題である。
[統合設計案](../../notes/design/2026-12-15-unified-inference.md)の目標と
[解決済みの核の保証](../../lean/ASSURANCE.md)の区別も参照。
