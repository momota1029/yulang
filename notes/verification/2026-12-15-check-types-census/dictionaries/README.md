# 具体化地点で選ぶ辞書と再帰実行

2026-12-16。Lean は `cf99db7d5`。処理系は変更せず、`fe4948ed8` の release ビルドで
[原文](raw.csv)と[固定集合](outcomes.csv)を再計測した。Y2 は `a58eefc31`。
[前回](../parse/README.md)の Y2 の記録を使い、Y2 自体は再実行していない。

## §6 の範囲

[QualifiedExecution.sound](../../../../lean/Yulang/QualifiedExecution.lean) は
[統合設計](../../../design/2026-12-15-unified-inference.md) §6 の形で、
一般化した要求の具体化、使う場所の可視宣言による子までの選択、関連型と行の一致、
選んだ本体を実行して得る辞書を含めた安全性を扱う。
`coherent` は同じ可視宣言で同じ要求に到達する別々の具体化での出力の一致を示す。
いずれも `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` のみ。
`lean/` で `lake build --wfail` と `lake env lean --trust=0 -DwarningAsError=true Audit.lean`
が成功した。監査は Yulang 101,316 宣言、SpecExamples 41 宣言。Lean CI の実行例 13 本も成功した。

[具体例](../../../../lean/Yulang/QualifiedCall.lean)の `solution` は一つの公開スキームの
二つの解を構成する。`required` は片方で実際に要求を観測することから結果行の下界を得る。
`ambiguous` は両方が同時に見えるときに出力の違いで一方を選べないことを示す。

未対応は一般の宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の
4 項目。今回、辞書の項目のうち、具体化する時点で選ぶ実装と直下の前提を親へ渡す処理を
有限観測に接続した。要求の生成・共有や複数の method は残る。完了に移した項目はない。

## CLI との照合

[照合器](../../../../tools/census/QualifiedExecution.lean)は `Pick 'c 'k` の第 1 引数を
一項目の構造体で 0、1、2、3、4、8、16 回包む。内側の実装が純粋なら 9 を返す。
`ask` を使えば要求に 9 を載せ、17 と 42 の二通りで再開する。各段の `where` で
子の関連行を親へ渡す。Lean では一項目の構造体をその項目と同じ配置で扱い、
親の method は子の関数をそのまま返す。重複する根を与えたときの閉包の長さ、
各段の関連型、行の射影、要求のキーと重み、引数と応答後の値を調べる。
Rust の CLI は一般化した `at` と具体化後の `probe` の公開型を全文照合し、
実行結果を Lean と比較した。負例は子の実装を取り除いた場合と二つ見せた場合で、
Lean の選択結果とリンク失敗、CLI の診断を照合した。[正常例 21 件、負例 12 件](agreement.csv)
が一致した。負例の `Unknown` は CLI での `Unknown("Pick")` を指す。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
(cd lean && lake build Yulang.QualifiedCall &&
  lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/QualifiedExecution.lean \
    "$PWD/../target/release/yulang")
```

この照合では同じ形式の例を両言語で組み立てた。各 CLI 入力から任意の核の式を復元して
`Instance` を検査したわけではない。一般化した `at` の表示は固定の期待値と比較する。
また、二引数の role と単項の role は Rust の処理経路が違う。別途、次の単項の例では
`wrapper` の `impl` に `Unsupported(ImplDeclaration)` が出た。上の 33 件には含めない。

```yu
act ask:
    our get: int -> int
role Observe 'c:
    type value
    type effects
    our c.observe: [effects] value
struct inner {x:int} with:
    impl Observe:
        type value=int
        type effects=[ask]
        our p.observe=ask::get p.x
struct wrapper 'a {x:'a}
impl Observe (wrapper 'a) where Observe('a,value=int,effects='e):
    type value=int
    type effects='e
    our p.observe=p.x.observe
our at c=c.observe
our probe ()=at (wrapper {x:inner {x:9}})
catch probe(): ask::get x,k -> k 17
```

## 原文、固定集合、時間

[実行条件と集計](raw.md)は[原文の手順](../../../../tools/census/raw_runs.md)による。
旧計測ディレクトリの消失に伴い、照合用 JSONL は[保存した原文計測](../parse/raw.csv)の
`file` を固定集合のキーに戻し、`host` と `y2_status`、`y2_stdout`、`y2_wall_ns`、
`y2_timeout_s` を読み直して作った。runtime の期待値は引き続き Y2 の `cases.toml`。
全 162 本で元ファイルの SHA-256、型検査、正常終了、標準出力と診断の一致判定、
ファイル照合の判定が前回と同じ。実測の標準出力が変わったのは時刻を含む 3 本だけ。
[一致に含めなかった 67 件の理由](../parse/reasons.csv)は変わらない。

|原文|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|102|91|72|24 / 28|
|うち一時ファイルあり 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

[固定 610 件](outcomes.csv)は型検査成功 302、実行成功 286。各行で前回の検査・実行の
状態と診断が一致した。型検査失敗 308 件は Unknown 127、InconsistentTypes 57、
Unsupported 51、Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。実行時失敗 16 件を含め、診断は diagnostic 欄に残した。
この欄は処理系が止まった理由を記録する。全ての診断が仕様上正当であることは未確認。

[交互計測](timing.csv)は[固定集合の手順](../../../../tools/census/runs.md)に従った。
基準版 `301c0cfdf` と共通の成功 193 件で推論中央値の合計は 57.75 → 64.29 ms、
95 件で増加。基準版と候補版の rlib が二つ残ったため、ビルド元を確認し、
実行プローブのリンク時だけ基準版の rlib を対象外にした。
両言語で推論と実行の時間がそろった 256 件で、Y3 は推論 162.81 ms、実行 83.35 ms。
Y2 は保存値で build_poly 67,720.80 ms、実行 14,745.38 ms。計測区間と負荷が異なる。
現行 examples・playground、Wasm、Rust のテスト全体は今回は再実行していない。
