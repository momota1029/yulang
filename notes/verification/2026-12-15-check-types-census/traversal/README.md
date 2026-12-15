# 単項 role の前提、二項演算での辞書走査、ファイルの可視性

2026-12-16。処理系は `17eea5ea7`。Lean は `10f6e6d39`。
[前回](../dictionaries/README.md)に残った単項の `Observe` が、子の辞書から
関連型と行を取得できるようになった。公開型は次のとおり。実行結果は 17。

```text
at: 'a -> ['e] 'b where 'a: Observe(value = 'b, effects = 'e)
probe: () -> [ask] int
```

## §6 の範囲

[設計文書](../../../design/2026-12-15-unified-inference.md)の追補に、
`Traversal.sound` と `Files.sound` の前提を記録した。二項演算で直接の前提を
使うときの走査順と解決済みの範囲、読み込み記録の検証と選択された辞書の
所属ファイルを扱う。4 項目のうち完了に移したものはない。

- 宣言解決にはパス候補の作成、名前の解決、アクセス権の導出が残る。
- 一般の role 辞書には要求の生成と共有、複数の method や関連出力が残る。
- 一般の payload と Rust の伝播・スキームとの一般の対応は未対応。

[照合器](../../../../tools/census/QualifiedExecution.lean)で単項と二項それぞれ
正常 21 件、子の欠落・重複 12 件を検査した。[66 件](agreement.csv)すべて一致。
Lean 側でも単項の引数リストと一段の矢印を使い、0、1、2、3、4、8、16 段の転送で
行と戻り値を照合した。公開型の全文は固定の期待値を用いた。前回と同じ release CLI を
作る手順を使った。debug CLI は入れ子 3 段で構文の深さ制限に当たるため、この表には含めない。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang
(cd lean && lake build --wfail &&
  lake env lean --trust=0 -DwarningAsError=true Audit.lean &&
  lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/QualifiedExecution.lean \
    "$PWD/../target/release/yulang")
```

公理監査は Yulang 101,464 宣言、SpecExamples 41 宣言。両定理は
`propext`、`Classical.choice`、`Quot.sound` のみ。Lean CI の実行例 13 本、
`cargo test --locked -p yu-core -p yu-playground --all-features -j4` の
1,408 件、整形、依存グラフ、workspace の check、yu-core 単体の
`clippy --no-deps --all-features --all-targets -- -D warnings` が成功した。
依存先も lint すると chasa-recover の既存の警告 5 件で停止する。

## Yumark の測定

[前の生成器](../cycle/yumark/scale.py)による文書を同じ順序で HTML と Markdown に
描画し、両方の全文を毎回照合した。各ノードで role を選び、左右の結果を連結する。
[変更前](old.jsonl)は `7ac6f1ab4`、[変更後](new.jsonl)は走査の変更単体 `5732397ae`。
表は検査・特殊化・命令生成と公開型取得を含む時間の中央値（最小–最大）、単位 ms。
最終列は子の辞書の検索回数。

|木|葉|変更前|変更後|検索回数の変化|
|---|---:|---:|---:|---:|
|左寄せ|64|15.97 (14.65–16.02)|7.33 (7.05–7.68)|8,064 → 252|
|平衡|128|13.60 (13.45–13.72)|9.23 (8.63–10.52)|3,584 → 1,016|
|平衡|1,024|114.00 (111.85–130.09)|56.07 (54.98–57.47)|36,868 → 4,092|
|平衡|4,096|524.24 (514.32–526.71)|249.54 (244.79–255.93)|180,228 → 16,380|
|左寄せ|128|拒否|9.00 (8.91–9.85)|508|
|左寄せ|512|拒否|29.40 (28.83–29.72)|2,044|
|左寄せ|1,024|拒否|54.06 (53.49–54.73)|4,092|

平衡 4,096 葉の実行中央値は 12.36 → 3.53 ms、命令語数は 122,853 → 16,383。
平衡 128 葉だけ公開型が最後まで得られた。他の行では `doc: …` が残る。

閉じた呼び出しでの検索は各形式で各辺を一度ずつ、合計 4(n−1) 回になった。
公開型が得られた入力は推論側でもう一度同じ回数を要する。全試行で回数を照合した。
元の閉じた呼び出しの回数は平衡で 4(n log₂ n − n + 1)、左寄せで 2n(n−1)。
この差を見るため、平衡では 128 から 4,096 葉、左寄せでは以前の深さ制限の前後を測った。
対象は二つの異なる直接の前提に同じキーを渡して固定の整数・文字列演算をする純粋な形。
文字列自体の連結コスト、一般の再帰や全推論の線形時間は主張しない。

Linux x86-64、i7-12700 の論理 CPU 19、Rust 1.100.1、release、カウンターあり。
各点 1 回の予熱と 3 回の本計測。測定は変更前の拒否を含め 3 プロセス、
検査と実行の合計は 10 秒未満。各版の作業ツリーで次の手順を使う。
入力は `scale.py` の `generate("chain-infer", n)` または `generate("infer", n)` を
それぞれ `$out/chain-infer/$n.yu`、`$out/infer/$n.yu` に保存する。
変更後だけ末尾に `"$out"/chain-infer/{128,512,1024}.yu` を足す。

```sh
python3 -B tools/census/inference_time/yumark_build.py "$out"
taskset -c 19 "$out/bench" 2097152 30 "$out"/chain-infer/64.yu "$out"/infer/{128,1024,4096}.yu
```

## 原文と固定集合

[原文](raw.csv)と[実行条件](raw.md)は前回と同じ Y2 `a58eefc31` の照合記録を利用。
runtime 128 件で型検査成功 102、正常実行 91、標準出力一致 72、負例の診断一致 24/28。
Y2 の fixture を必要とした 27 件を含む。ファイル内容は 20/20 一致。
examples 34 件で型検査成功 27、正常実行 27、標準出力一致 23。移植を含めない。
前回と同じ判定。現行の全サンプルと Wasm での実行は再計測していない。

[固定 610 件](outcomes.csv)の型検査成功 302、実行成功 286。前回と全件で成否と
診断欄が一致した。失敗 308 件は Unknown 127、InconsistentTypes 57、Unsupported 51、
Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。診断の妥当性は個別の検討が残る。

[交互計測](timing.csv)は[固定集合の手順](../../../../tools/census/runs.md)による。
基準版 `301c0cfdf` と共通で型が表示できた 193 件の推論中央値合計は 74.74 → 81.65 ms、
94 件で増加。両言語で時間がそろった 256 件について Y3 は推論 215.86 ms、実行 98.47 ms、
Y2 は保存値で build_poly 67,720.80 ms、実行 14,745.38 ms。計測区間が異なり、今回の
固定集合の計測は別のビルドと時間帯が重なった。全体の速度改善を裏付ける結果は得ていない。
