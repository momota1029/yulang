# 標準宣言の再利用と未使用関数の型検査

2026-12-16。対象は `0eb3b4f4e`、`9c0a2d420`、`bd77abfaa`。
[前回](../nominal-where/README.md) の実装 `e29ca216c` と比較した。

## どこまで確認できたか

- [PreparedDeclarations.exact](../../../../lean/Yulang/PreparedDeclarations.lean)
  は同一の宣言環境と操作の型の下で、辞書列の任意の先頭部分を先に準備した
  推論器と一括推論の等しさを示す。`sound` は実行の安全性を引き継ぐ。
  Rust では標準 prelude の同じインスタンスに限り、スレッドごとに準備した
  宣言を新しい名前表に入れる。関数の再利用、名前の遮蔽、失敗後の利用、
  別インスタンスとの分離をテストした。Rust の共有の正しさは証明の範囲外。
- [CheckedGroups.all_checked](../../../../lean/Yulang/CheckedGroups.lean)
  は推論成功時、未使用の再帰成分と impl 本体も含めて各式の導出を回収する。
  Rust では、積やリストがなくても矢印を要求するならスカラーの到達を検査する。
  以前は `our bad () = 1 true` が通り、公開型が `…` になった。
  [回帰テスト](../../../../crates/yu-core/tests/script_order.rs) は同じ 6 例に
  無関係なレコードがある場合とない場合を検査し、通常の関数適用と
  関数を含む union を作るだけの式も検査する。
- [MethodCallbacks.sound](../../../../lean/Yulang/MethodCallbacks.lean)
  は受け手と関数を辞書に渡すとき、組の評価の行と関数の潜在行を区別する。
  境界を通した潜在行が辞書の要求に合うことを仮定する。
  Rust への一般の高階 method 引数の導入と、role の省略行の扱いは未完。

[§6 の追補](../../../design/2026-12-15-unified-inference.md) を参照。
未完の大項目は宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 件。今回完了した大項目は 0 件。

## 互換性

[Y2 原文](raw.md) の [162 件](raw.csv) は Y2 の fixture 置換のみを含む。
runtime 128 本のうち型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples 34 本のうち型検査と正常実行 27 本、
標準出力一致 23 本。前回と各入力の成否は同じ。出力が前回と異なる
3 本はいずれも実時計を読む例。[現行](current.csv) の examples 47 本と
playground 11 本は全件が型の省略なしで検査を通り、ネイティブ実行に成功。
ブラウザと Wasm は今回未検証。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件。型検査失敗は Unknown 125、InconsistentTypes 57、
Unsupported 51、Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、
ModuleLoad 3、UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、
UnresolvedMethod、MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。
[322 件の理由](../command/reasons.csv) と診断の分類は変わらない。
適用の検査が早くなり、次の 2 例は原文とコメント除去版の両方で
InconsistentTypes の指す範囲が変わった。

| runtime の負例 | 前回 | 今回 |
|---|---|---|
| not_callable_error.yu | `2` | `1 2` |
| subtype_fallthrough_con_to_fun.yu | `2` | `f 2` |

## 推論時間

release、Linux、CPU 19 固定。標準の宣言の初期化が繰り返される費用を調べた。
同じスレッドの 2 回目から、標準の名前表とカタログなどの複製は残る。
利用者の入力の推論結果は再利用しない。

[前回との交互比較](paired.csv) では両版の計測用プロセスを維持し、
固定集合の同じ入力について毎回、各版の CLI で得た公開型の全文または
エラーの種別を照合した。1 回の測定で各入力の初回を除く 3 試行の
中央値を取った。これを 3 回行い、両方で型検査成功の 304 件について
各入力の 3 回の中央値を合計した。284 件で短縮した。
区間の中央値の合計は全体の中央値と一致するとは限らない。

| 区間 | 前回 (ms) | 今回 (ms) |
|---|---:|---:|
| general | 142.50 | 119.20 |
| open | 22.05 | 22.13 |
| 推論全体 | 167.88 | 144.62 |

プロセスを毎回起動する場合は、`yulang check --types examples/08_types.yu`
を各版で交互に 4 回実行し、公開型の全文を照合した。起動を含む経過時間は
初回を除く 3 回の中央値で 7.58 → 7.55 ms、範囲は 7.56–8.20 → 7.05–8.06 ms。
この 1 本では単発 CLI の高速化を確認できない。

[短い入力](plain.csv) と [型引数のある命令](commands.csv) は
公開型を照合しつつ初回を除く 9 回の中央値を比較した。1,024 呼び出しで
前者は 3.88 → 3.68 ms、後者は 11.12 → 11.52 ms。
大きな文書の計算量はこの測定では判定できない。

[基準版 301c0cfdf との比較](timing.csv) は両版で型検査成功の 193 件で
推論の合計が 52.09 → 45.88 ms、57 件で増加した。
Y2 と実行時間を比較できる 257 件の合計で Y3 の推論は 133.47 ms、
実行は 83.73 ms。保存した Y2 の build_poly は 67,869.30 ms、
実行は 14,746.04 ms。測定区間は言語間で異なる。

## 検証と再現

整形、依存グラフ、workspace check、yu-core の全 feature の clippy、
yu-core と yu-playground の全 feature の 1,445 テスト、Lean CI の実行例 13 本が成功。
公理監査は Yulang の 102,302 宣言と SpecExamples の 41 宣言で通過。
追加定理の依存は propext、Classical.choice、Quot.sound の範囲内。
Lean と release CLI の [24 件](../nominal-where/nominal.csv) と
[162 件](../where/members.csv) の比較も再実行し、前回の記録と一致した。

計測器は [inference_time](../../../../tools/census/inference_time/) を使った。
固定 610 件の交互比較は基準版と 1 回、前回と 3 回で各 2.48–3.16 秒。
`$pair` には比較する計測用バイナリとリビジョンを base、candidate として置く。
`$old` と `$new` は同じソース集合に対する各版の check_types_census の出力。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
t=tools/census/inference_time
python3 -B "$t/measure.py" "$pair" "$old" "$new" "$pair/comparison.jsonl"
python3 -B "$t/report.py" "$pair/comparison.jsonl" "$pair/timing.csv"
python3 -B "$t/role_inputs.py" "$pair/base" "$pair/candidate" plain
python3 -B "$t/role_inputs.py" "$pair/base" "$pair/candidate" commands
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/NominalRequirements.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang" --where
```
