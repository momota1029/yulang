# 子ファイルに引き継ぐ値と外から使える名前

2026-12-16。[前回](../module-paths/README.md) に続き、[§6 の追補](../../../design/2026-12-15-unified-inference.md)
の字句スコープを検査した。

## 証明と対応範囲

[LexicalFiles.sound](../../../../lean/Yulang/LexicalFiles.lean) は子の初期化に使う
外側の環境を、[探索した経路](../../../../lean/Yulang/FileSearch.lean)の宣言から導く。
経路上のファイルごとの公開名の重複を拒否し、親の非公開値も含めて順に初期化する。
利用側の式では、束縛変数以外は到達先ファイルの公開名に限られる。
名前を変数の位置に直したプログラムについて、任意の具体化、環境、深さで
`SafePrefix` を得る。辞書要求と子宣言、各ファイルの解析結果・同一性を入力とする。
この経路に含めていない兄弟、子より後の宣言、前方参照と再帰の解決は残る。
未完了の大項目は宣言解決、一般の role 辞書、一般の payload、Rust の伝播と
スキームの対応の 4 件。今回完了した大項目は 0 件。

[照合器](../../../../tools/census/FileModules.lean) で前回の [64 件](../module-paths/modules.csv)
の期待値を新しい推論から再計算し、CLI の結果も含めて一致した。
[追加の 372 件](lexical.csv) はファイルの深さ 1 から 5 まで。
`bindings` は各祖先が `x` を持つかのビット列で、最下位が入口。
各祖先に別の非公開値を置く。次の 6 通りを全 62 配置で検査した。

| mode | 到達先と参照方法 | 成功 | 拒否 |
|---|---|---:|---:|
| 0 | `pub result=x` の後に `my result=90` | 57 | 5 |
| 1 | `pub x=x` の後に `my x=90` | 57 | 5 |
| 2 | 親が公開した `result` と子の非公開の `result` | 0 | 62 |
| 3 | 同じ子で `result` を二度公開 | 0 | 62 |
| 4 | `pub result arg=x` に 75 を渡し、親の値を読む | 57 | 5 |
| 5 | `pub result x=x` に 75 を渡し、引数を読む | 62 | 0 |

成功例は Lean の推論・実行結果と最も近い定義から独立に求めた値の両方を照合した。
公開型の文字列と拒否時の Unknown / Duplicate の区別は照合器側で検査した。
この実験で Rust 全体の同値性は示していない。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/FileModules.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/FileModules.lean "$PWD/../target/release/yulang" --lexical
```

## 互換性と計測

Rust と標準ライブラリは変更していない。再ビルドした CLI の SHA256 は
[前回の原文測定](../module-paths/raw.md) と一致。Y2 の fixture 置換込みの 162 本を
再測定し、runtime は型検査 102/128、正常終了 91/128、標準出力一致 72/128、
負例の診断一致 24/28。examples は型検査・正常終了 28/34、標準出力一致 24/34。
[前回の原文結果](../module-paths/raw.csv) から標準出力の変化は時計を使う 3 本だけ。
[現行の examples と playground](../module-paths/current.csv) の計 58 本は
公開型の省略なしで全件が型検査とネイティブ実行に成功した。

`lake build --wfail` は 1,549 件。公理監査は Yulang 102,904 宣言、
SpecExamples 41 宣言で通過し、Lean CI の実行例 13 本が成功した。
`LexicalFiles.alias_slot` の依存は propext、Quot.sound。
`FileSearch.trace_exact` と `LexicalFiles` の `link_exact`、`resolve_exact`、
`exported`、`sound` の依存は propext、Classical.choice、Quot.sound。

[固定 610 件](outcomes.csv) は型検査失敗 304 件、実行失敗 16 件、成功 290 件。
公開型と診断分類に差はなく、[320 件の理由](../module-paths/reasons.csv) は前回と一致した。
型検査失敗は Unknown 125、InconsistentTypes 57、Syntax 45、Unsupported 43、
UnboundRoleRow 8、Unhandled 5、Arity と BeforeInitialization 各 4、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous、UnsatisfiedDerive、ModuleLoad 各 1。

[推論時間](timing.csv) は [前回](../module-paths/README.md) と同じ
`6459838ec` の計測用バイナリを使用して再測定した。Linux の CPU 19 で
`301c0cfdf` と順番を交替して初回を除く 3 回の中央値を採用し、共通して型検査に
成功した 193 件の合計は基準版 61.419 ms、今回 52.524 ms。
Y2 の保存結果と対応する 259 件で Y3 の推論合計 149.49 ms、実行合計 100.94 ms。
Y2 の build_poly は 68,092.90 ms、実行は 14,747.12 ms。計測区間は異なる。
今回の Lean 側の変更で Rust が高速化したという意味はない。
