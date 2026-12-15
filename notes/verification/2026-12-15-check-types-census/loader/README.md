# ファイル依存の探索と名前指定 import の計測

2026-12-16。Rust は `68d7ebbff`、Lean は `fca2811da`。
[前回の記録](../members/README.md) と [統合設計の §6 追補](../../../design/2026-12-15-unified-inference.md) を参照。

## §6 と CLI の照合

[Discovery.sound](../../../../lean/Yulang/FileDiscovery.lean) で、外部の読み込み記録と
その検査成功の仮定を外した。推論の成功から実際に生成したファイル一覧の
到達可能性、すべての依存の一意性と順序、選択した辞書の可視性、任意の深さの
`SafePrefix` を得る。宣言の解決では、候補列の生成、宣言の所属、字句的な
アクセス権がまだ入力である。一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応と合わせて大項目は 4 件残り、完了した大項目は 0 件。

[比較器](../../../../tools/census/FileDiscovery.lean) は `mod` と `use mod`、
親の配置 4 通り、子の配置 5 通りを組み合わせる。
[40 件](files.csv) の配置番号は 0 が欠落、1 が同階層のファイル、
2 がサブディレクトリの mod.yu、3 が両方、4 が入口へのシンボリックリンク。
成功 8 件でファイル一覧と別名経由の計算結果 42 を確認した。
残りも Missing 14 件、Conflict 14 件、Cycle 4 件で Lean は拒否し、
CLI が該当の診断を返した。Lean 単体では共有する依存、一覧の欠落、入口を
含まない閉路も検査した。一般のファイルシステムと Lean の一致は未証明。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/FileDiscovery.lean "$PWD/../target/release/yulang"
```

公理監査は Yulang 102,017 宣言と SpecExamples 41 宣言で成功した。
`Discovery.sound` は propext、Classical.choice、Quot.sound のみ。
Lean CI の実行例 13 本、Rust の fmt、依存グラフ、workspace check、yu-core の
全 feature の clippy、yu-core と yu-playground の全 feature の 1,430 テストが成功した。

## 名前指定 import

ユーザー定義モジュールの公開表を名前ごとに引く。従来は指定ごとに全体を
走査し、複数名の指定では全公開名の表を複製していた。今回の構成では
公開名 2,048 個に対する 1,024 回の全表走査を 2,048 回のハッシュ検索に置き換えた。
glob と標準ライブラリの公開表構築は対象外。CLI 全体の計算量は別途検討が必要である。

`5a3124001` と変更後の release CLI で、以下の 70,411 バイトの入力を
`yulang check /tmp/yu-loader-imports.yu` に渡した。Linux で CPU 0 に固定し、
起動を含む経過時間を monotonic_ns で測った。各 1 回の予熱後に先行する版を
交互に変えて 3 組、計 8 プロセス、合計 1.52 秒。全回終了値 0 で出力なし。

```python
from pathlib import Path
n = 2048
Path("/tmp/yu-loader-imports.yu").write_text(
    "mod m:\n"
    + "".join(f"    pub item{i}={i}\n" for i in range(n))
    + "".join(f"use m::{{item{i}, item{i+1}}}\n" for i in range(0, n, 2))
    + "item0\n"
)
```

| 版 | 1 (ms) | 2 (ms) | 3 (ms) | 中央値 (ms) |
|---|---:|---:|---:|---:|
| 変更前 | 340.24 | 345.54 | 347.60 | 345.54 |
| 変更後 | 27.33 | 31.02 | 29.52 | 29.52 |

この入力の中央値の比は約 11.7 倍。一般のスクリプトでの速度比は示していない。

## 互換性と固定集合の計測

[原文の実行](raw.md) と [照合結果](raw.csv) では、Y2 runtime 128 本のうち
型検査成功 102 本、正常実行 91 本、標準出力一致 72 本。負例の診断は 24/28、
ファイル内容は 20/20。examples は 34 本中 27 本が正常実行、23 本が標準出力一致。
前回から標準出力が変わったのは時計を読む 3 本。全 162 本で入力の SHA256、
正常実行、出力一致の判定、診断一致の判定は変わらない。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、正常実行 288 件。
成否と診断分類は前回と同じで、[失敗理由](../command/reasons.csv) に変更はない。
型検査失敗は Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField・AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

[固定集合の手順](../../../../tools/census/runs.md) による [交互計測](timing.csv) では、
基準版 `301c0cfdf` と `fca2811da` の両方で型がすべて表示された 193 件の
推論中央値の合計が 53.62 → 60.41 ms。104 件で増加した。この比較は
基準版以降のすべての変更を含む。両言語で計測値がある 257 件では
Y3 の推論 151.05 ms、実行 82.52 ms。保存済みの Y2 は build_poly
67,869.30 ms、実行 14,746.04 ms。測定区間は異なる。
