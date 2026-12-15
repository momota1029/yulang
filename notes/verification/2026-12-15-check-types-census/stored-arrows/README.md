# enum に格納する関数と再帰する戻り型

2026-12-16。[前回](../inherited/README.md) に続き、`c5861ade5` を検査した。

## §6 の範囲

[StoredArrows.sound](../../../../lean/Yulang/StoredArrows.lean) は構成子に
格納する関数と、タグごとに型の異なる値を受け取る各腕を扱う。
格納時の行は関数を作った式の行に収まる。腕は束縛を一つ増やして
推論し、スキームの具体化から任意の再帰展開回数と観測の深さについて
選択後の安全性を導いた。前提は[設計の追補](../../../design/2026-12-15-unified-inference.md)
に記した。解決済みのタグとレイアウトを使う。再帰するデータ型の
符号化全体、Rust の制約伝播と実行時の表現の証明は残る。§6 の未完の
大項目は宣言解決、一般の role 辞書、一般の payload、Rust の伝播と
スキームの対応の 4 件。大項目の完了は今回 0 件。

[有限比較](../../../../tools/census/StoredArrows.lean) は二つの親の
許可集合 4 種類、格納する関数の要求 3 種類、呼び出しの有無の
[24 件](stored.csv)。Lean の残余行の検査と照合し、受理と公開型と
実行結果の一致が 16 件、許可外の要求の拒否が 8 件。前回までの
method、関連型、高階引数、継承の 286 件も再度一致した。
いずれも `check --types` と `run --print-roots` の両方を使った。

## Y2 原文と固定集合

[原文](raw.md) と[入力別の結果](raw.csv) は Y2 の実行時の fixture 置換を含む。
runtime は 128 本中、型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples は 34 本中、型検査と正常実行 27 本、
標準出力一致 23 本。[現行](current.csv) の examples 47 本と playground
11 本は全件が公開型の省略なしで型検査を通り、ネイティブで実行できた。
今回はブラウザと Wasm を未検証。

`yumark_value_model_poc.yu` では、前回止まった
`yumark_node::inject thunk -> walk backend (thunk())` の腕が通るようになった。
切り分けのために `render_children` の本体を次の形にしたとき、
`walk` と `render_children` の両方を推論できた。

```yulang
case children:
    [] -> []
    [child, ..rest] -> [walk backend child] + render_children backend rest
```

原文は引き続き 30 行目で `Unsupported(WhereClause)`。
`std::data::list::view_raw [1]` 単独で `Unknown("view_raw")` となる。
`join_parts` もリストパターンに替えた文書全体では、次に
`paragraph (list yumark_node)` の実引数の検査が `Unsupported(TypeExpression)`
になる。切り分け用の変更は実行数に含めない。
名前付き関数を直接格納する経路を検査した。無名ラムダをその場で
格納する例は未対応である。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件。前回と型表示、診断分類、成否は同じである。実行結果が
変動したのは時計を読む 3 例とそのコメント除去版。[失敗の理由](reasons.csv)
では上記の Yumark の原文とコメント除去版の説明を更新した。
型検査失敗の内訳は Unknown 125、InconsistentTypes 57、Unsupported 51、
Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

## 推論時間

[前回の実装 f2f024bf2 との比較](paired.csv) では両方で型検査成功の 304 件の
推論時間の合計が 146.2570 → 146.2565 ms。163 件で短縮し、全体の差は小さい。
[基準版 301c0cfdf との比較](timing.csv) は両版で成功の 193 件で
49.76 → 40.67 ms。保存した Y2 の計測と対応する 257 件の合計は Y3 の
推論 119.14 ms、実行 81.25 ms。Y2 の build_poly は 67,869.30 ms、
実行は 14,746.04 ms。言語間の測定区間は異なる。

位置引数を持つ閉じた構成子では、各引数の型を宣言順に直接検査した。
仮の二つのレコードを突き合わせる処理と、直後に捨てる受け手の構築を省いた。
[追加の計測](doc.csv) は同じ宣言で `node::text "part"` を 256 個含む
リストを返す関数 1 個。公開型は両版で `doc: () -> list (node)`。
推論時間は前回 1.332 ms（範囲 1.176–1.336）、今回 0.701 ms
（0.683–0.743）。この入力では約 47% 短縮した。計測器が数える
require と flow の呼び出し回数は両版で 257 と 769 だった。
入力サイズは 1 種類で、巨大文書での計算量や実行速度は未確認。

Linux の CPU 19 に固定した release 版で、各比較につき 2 プロセスを
維持し、入力ごとに実行順を交替した。初回を除く 3 回の中央値を採用した。
計測区間は前回との比較 2.80 秒、基準版との比較 2.30 秒、文書 0.03 秒。
文書の最初の試行は期待する公開型の末尾の改行が抜けており、初回の
照合で停止した。CLI の出力を改行ごと保存し、再度比較した。

## 再現

整形、依存グラフ、workspace check、yu-core 全 feature の clippy、
yu-core と yu-playground 全 feature の 1,457 テスト、Lean CI の
実行例 13 本が成功した。公理監査は Yulang 102,370 宣言、SpecExamples
41 宣言で通過。`StoredArrows.sound` の公理は propext、Classical.choice、
Quot.sound。固定入力の検査と時間は[計測手順](../prepared/README.md)に従う。
追加の照合は以下で実行できる。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/StoredArrows.lean "$PWD/../target/release/yulang"
```

追加の文書は、次の Python をリポジトリのルートで実行して生成する。
`measure.py` の二つの入力ディレクトリに同じ `doc` を指定する。

```python
import json, subprocess
from pathlib import Path

p = Path("doc/corpus/doc.yu")
p.parent.mkdir(parents=True)
p.write_text("act ask:\n    our get: () -> int\nenum node:\n    text str\n"
             "    inject (() -> [ask] node)\nour doc () = ["
             + ", ".join(['node::text "part"'] * 256) + "]\n1\n")
out = subprocess.check_output(["target/release/yulang", "check", "--types", p], text=True)
Path("doc/results.json").write_text(json.dumps([dict(file=str(p.resolve()), status="ok", out=out)]))
```
