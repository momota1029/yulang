# 子 module の探索と role に宣言した関連行

2026-12-16。[前回](../recursive-tags/README.md) に続き、`f884a652f` と
`6459838ec` を合わせた状態で検査した。

## §6 と CLI の照合

[FileSearch](../../../../lean/Yulang/FileSearch.lean) は一段あたり高々四つの
候補からの選択と一意性、経路をたどれることと公開範囲・循環を検査した経路の存在の
同値を示す。[FileModules.sound](../../../../lean/Yulang/FileModules.lean) は
経路と公開値を解決する推論から、任意の具体化、環境、深さでの安全性を導く。
ファイル情報、子宣言、順序付き非再帰束縛、外側の環境は入力。
[照合器](../../../../tools/census/FileModules.lean) は通常ファイルと
`mod.yu`、直接実行と親経由、四候補の有無を組み合わせた [64 件](modules.csv) で
Lean の解決・推論結果と CLI の受理、値、拒否を照合した。公開型と診断種別は
照合器が別途検査する。Rust では同じ実体を指すリンクによる循環も回帰検査した。

[RoleRowHeaders.sound](../../../../lean/Yulang/RoleRowHeaders.lean) は
二つ以上の method に対する一つの関連行の宣言から辞書の署名を構築し、
推論の成功から安全性と自由な行の排除を導く。行の分類と識別子は入力。
[Members](../../../../tools/census/Members.lean) の署名もこの変換を通すようにし、
162 件で以前と一致した。他の比較 215 件も再実行して一致した。
[設計の追補](../../../design/2026-12-15-unified-inference.md) に各定理の範囲を記した。
宣言の解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応は
引き続き未完了。今回この 4 項目から消えた項目はない。

## 原文と固定集合

[原文の集計](raw.md)と[入力別の結果](raw.csv)は Y2 の fixture 置換を含む。
runtime 128 本で型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples 34 本で型検査と正常実行は 27 → 28 本、
標準出力一致は 23 → 24 本。`realm-band-cache/math.yu` の単独実行が増えた。
[現行](current.csv)の examples 47 本と playground 11 本は公開型の省略がなく、
型検査とネイティブ実行が全件成功した。ブラウザと Wasm は今回未検証。

残る examples 6 本のうち `yumark_static_vocab_poc.yu`、
`yumark_typed_static_vocab_poc.yu`、`yumark_typed_structure_poc.yu`、
`yumark_value_model_poc2.yu` は [§6.1](../../../../spec/06-roles.md) の仕様差。
`render_doc`、`render_yumark`、`render_text` などの自由な戻り行 `'e` に対し、Y3 では `type effects` と
各実装での行指定が必要である。原文での最初の診断を記録し、移植後の動作は未確認。
`yumark_lowering_plain_text_poc.yu` は引用構文の解析、
`yumark_value_model_poc.yu` は `walk` の where と
[前回切り分けた](../recursive-tags/README.md) `view_raw` が残る。

[固定 610 件](outcomes.csv)は型検査失敗 306 → 304 件、実行失敗 16 件、
正常実行 288 → 290 件。変化は `math.yu` と上記の関連行 4 本の原文・コメント除去版。
既存の成功例での差は時計を読む 3 本とそのコメント除去版の実行値のみ。
[失敗理由](reasons.csv)は 320 件。型検査失敗の内訳は Unknown 125、
InconsistentTypes 57、Syntax 45、Unsupported 43、UnboundRoleRow 8、
Unhandled 5、Arity と BeforeInitialization 各 4、UnknownDeriveField、
AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous、UnsatisfiedDerive、ModuleLoad 各 1。

## 宣言位置と計測

method の環境を決めるために struct 全体から宣言位置を探していた。
現在は宣言を処理している時点の位置をそのまま渡す。
[前回 24074aca7 との比較](paired.csv)で共通成功 304 件の推論合計は
152.920 → 150.651 ms（−1.48%）。171 件で短縮し、各入力の時間比の中央値は
0.980。最大の増加は `file_text_with_undet_last_write_wins.yu` の
3.031 → 3.538 ms で、両版の標本範囲は重なる。

[同一 module に 1,024 個の struct を宣言した入力](companions.csv)は
39.512 ms（38.170–43.890）→ 38.670 ms（38.403–38.850）。制約の回数は一致した。
実行結果は `run roots [42]`。この標本でも範囲が重なり、速度差は確定できない。
次の Python で計測用の入力を生成した。

```python
from pathlib import Path
source = "mod shapes:\n    my base = 40\n"
for i in range(1024):
    source += f"    pub struct point{i} {{ x:int }} with:\n        pub p.answer = base + p.x\n"
Path("companions.yu").write_text(source + "(shapes::point1023 {x:2}).answer\n")
```

[基準版 301c0cfdf との比較](timing.csv)は共通成功 193 件の推論合計が
53.092 → 44.434 ms。保存した Y2 の測定と対応する 259 件は Y3 の推論
127.21 ms、実行 85.32 ms。Y2 の build_poly は 68,092.90 ms、
実行は 14,747.12 ms。言語間で計測区間が異なる。

[計測手順](../prepared/README.md) に従い Linux の CPU 19 に固定した release 版で
比較ごとに 2 プロセスを維持し、入力ごとに順番を入れ替えた。初回を除く 3 回の
中央値を使用し全標本を保存した。計 6 プロセスで基準版との比較 2.42 秒、
前回との比較 2.97 秒、struct の比較 0.47 秒。実行時間は別に `runtime.py` で
各成功例の 3 回の中央値を記録した。

## 検証

fmt、依存グラフ、workspace の check、yu-core の全機能・全ターゲットの
Clippy、yu-core と yu-playground の全機能の 1,472 テスト、Lean CI の実行例
13 本が成功した。公理監査は Yulang 102,779 宣言、SpecExamples 41 宣言で通過。
`FileSearch.bounded`、`RoleRowHeaders.projected` は propext、Quot.sound、
`FileSearch.select_exact`、`follow_exact`、`FileModules.sound`、
`RoleRowHeaders.sound` は propext、Classical.choice、Quot.sound に依存する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/FileModules.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang" --where
```
