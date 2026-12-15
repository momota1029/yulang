# 関連型の上界と構造型の推論時間

2026-12-16。対象は `727c63d07`、`fd6c17668`、`a3d13b2e0`、`e29ca216c`。
[前回](../where/README.md) に引き続き、Yumark で使う構造を検査した。

## §6 の範囲

[NominalRequirements.sound](../../../../lean/Yulang/NominalRequirements.lean) は、
明記した要求と本文の要求をまとめたスキームを用いる。辞書の入力が共通なら
型引数のない struct を指定する関連型の上界がすべて成立するかを一度に調べる。
有効な具体化について、検査の成功と選択した辞書での導出の同値を示した。
実行の安全性は `BindingClauses.sound` から引き継ぐ。本文からの要求と上界の
取り出しはまだ入力である。文字列の連結は [StringOrder.concat_sound](../../../../lean/Yulang/StringOrder.lean)
で評価順と行の上界を扱う。[統合設計の追補](../../../design/2026-12-15-unified-inference.md)
を参照。§6 の未完の大項目は宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 件。今回完了した大項目は 0 件。

[比較器](../../../../tools/census/NominalRequirements.lean) では、形の同じ
`node` と `other` を用いる。命令の値に現れない第 2 型引数、要求する上界、
辞書の関連型をそれぞれ 2 通り、上界を指定する位置を 3 通りに変えた。
[24 件](nominal.csv) は Lean の判定と release CLI の両入口が一致した。
受理 6 件は公開型全文と実行値を、拒否 18 件は型不一致の診断を比較した。
[前回の method 検査 162 件](../where/members.csv) も再実行して一致した。
これらは有限の照合であり、Rust のスキーム生成全体の証明は残る。

## 互換性

[現行の例](current.csv) は examples 47 本と playground 11 本がすべて
`check --types` とネイティブ実行に成功。公開型の省略はない。
ブラウザと Wasm は今回未検証。

[Y2 原文](raw.md) と[各入力](raw.csv) は runtime 128 本のうち型検査 102 本、
正常実行 91 本、標準出力一致 72 本、意図した診断 24/28 本。
examples 34 本のうち型検査と正常実行 27 本、標準出力一致 23 本。
Y2 の fixture 置換だけを含め、移植や切り出しは含めない。

`yumark_typed_structure_poc.yu` 原文は role の戻り行 `['e]` で止まる。
この行を外した調査用の入力では、HTML 側の cons と葉を使う部分で
`<span>Hi</span><empty></empty>` を生成した。全体では clock を使う
`leaf.payload.html()` が純粋な署名に合わない。原文の成功には数えていない。

[固定 610 件](outcomes.csv) の型検査失敗は 306 件、実行失敗は 16 件、
正常実行は 288 件。[個別の理由](../command/reasons.csv) は前回と同じ。
型検査失敗は Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

## 推論時間

`a3d13b2e0` は形の同値類ごとに矢印、リスト、名前付きの型、積のいずれかを
保持する。代表の番号から直接引き、循環の検査にも同じ表を使う。
この変更だけでは、型検査に成功した固定 304 件の最初の交互計測は合計
171.75 → 173.15 ms だった。`e29ca216c` は制約の有向辺のうち各変数への
最初の 1 本を配列に入れ、追加の辺と新しく生じた変数への辺をハッシュ表に入れる。
衝突の診断では両方の辺を調べる。

[短い入力](plain.csv) と [型引数を持つ命令](commands.csv) では
`fd6c17668` と `e29ca216c` を同じ CPU で交互に走らせる。
4～1,024 回の呼び出しで公開型の全文を毎回検査し、初回を除く 9 回の
推論時間の中央値を取った。構文解析、表示、実行時間を含めない。
後者は `doc.read (request())` を並べた関数であり、再帰する Yumark 文書
全体の計算量を判定するものではない。

| 入力 | 変更前 (ms) | 変更後 (ms) |
|---|---:|---:|
| `doc.read (request())` 1,024 回 | 13.441 | 12.052 |
| `d.read k` 1,024 回 | 3.785 | 3.815 |
| 固定 304 件の open | 26.63 | 22.73 |
| 固定 304 件の general | 140.72 | 146.72 |
| 固定 304 件の推論全体 | 171.00 | 172.94 |

[同じ機能を持つ 2 版の比較](paired.csv) は `measure.py` に同じ固定集合を
両側から与え、同じ CPU で 3 回測った。型検査成功 304 件について、各入力の
3 回の中央値の合計を示す。各回は初回を除く 3 試行の中央値。区間ごとの
中央値は合計の中央値と一致するとは限らない。open は `Graph::solve` の計測、
general はそれ以外の一般推論経路の計測である。open は約 15% 短縮した。
推論全体では 133 件で短縮、合計は約 1.1% 増加し、全体の高速化は確認できなかった。

[履歴上の基準版との交互計測](timing.csv) は [共通手順](../../../../tools/census/runs.md)
で実施した。基準版 `301c0cfdf` と今回の両方で公開型を完全に表示できた
193 件で推論の合計は 50.63 → 56.03 ms、95 件で増加。
Y2 と実行時間を比較できる 257 件の合計は Y3 の推論 140.01 ms、
実行 82.29 ms。保存した Y2 の build_poly は 67,869.30 ms、実行は
14,746.04 ms。測定区間は言語間で異なる。

## 検証

整形、依存グラフ、workspace check、yu-core の全 feature の clippy、
yu-core と yu-playground の全 feature の 1,443 テスト、Lean CI の実行例 13 本が成功。
公理の監査は Yulang の 102,276 宣言と SpecExamples の 41 宣言で通過。
`NominalRequirements` の 4 定理は propext、Classical.choice、Quot.sound、
`StringOrder.concat_lowering` と `concat_sound` は propext、Quot.sound に依存する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
# before と after は各コミットの計測用実行ファイル
python3 -B tools/census/inference_time/role_inputs.py "$before" "$after" plain
python3 -B tools/census/inference_time/role_inputs.py "$before" "$after" commands
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/NominalRequirements.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang" --where
```
