# 兄弟モジュールのファイル探索と取り込み（2026-12-16）

`65408a198` の Rust と、[§6 追補](../../../design/2026-12-15-unified-inference.md) の
`SiblingFiles.sound` を検査した。Rust とライブラリの変更はない。

## 実行照合

[照合器](../../../../tools/census/SiblingModules.lean) は Lean にファイルの写像を、
CLI に同じ構成の実ファイルを渡す。14 条件に、再公開が our か pub か、
取り込み順とパスの組、恒等関数の呼び出しの有無を掛けた。
`reverse=true` では取り込みを逆順にし、`relay.yu` を `entry/relay/mod.yu` に移す。
[112 件](modules.csv) 全てで合否が一致した。成功 64 件は実行結果の整数も一致した。
拒否 48 件は CLI の検査と実行の両方で想定した診断を確認した。未使用の子の
ファイル不在、二つの候補の衝突、初期化式の未定義名も含む。
別 band から元の our と再公開を読む場合は Lean 内だけで確認した。
公開型の一致や一般の Rust と Lean の対応を証明する検査ではない。

```sh
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/SiblingModules.lean "$PWD/../target/release/yulang"
```

Lean CI の実行例 13 本と公理監査（Yulang 103,814 宣言、SpecExamples 41 宣言）が成功した。
二つの sound の依存は `propext`、`Classical.choice`、`Quot.sound`。
`cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` も通った。

## 残る範囲と計測

§6 の宣言解決から、この断片で候補の表を外から与える前提を外した。
宣言解決全体、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応は残る。

[Y2 原文](raw.md) は Y2 ハーネスの置換を含め、runtime 128 件中、型検査 102、
正常終了 91、標準出力一致 72、負例の診断一致 24/28。examples 34 件中、型検査と
正常終了 29、標準出力一致 25。[入力別](raw.csv) のうち前回から出力が変動したのは
時計を使う 3 件。現行例 58 件は公開型の省略なしで全件成功した。

[固定 610 件](outcomes.csv) の合否、型検査の原因、公開型は前回と一致した。
成功 293、型検査失敗 301（Unknown 126、InconsistentTypes 57、Syntax 45、
Unsupported 39、その他 34）、実行失敗 16。[317 件の理由](../list-view/reasons.csv) は変わらない。

[再計測](timing.csv) は CPU 19、各入力の中央値を合計した。共通で成功した 193 件で
`301c0cfdf` は 53.455 ms、前回と同じ `9881cb87f` は 46.622 ms。
Y2 の保存値と比較できる 262 件で Y3 の推論は 138.418 ms、実行は 85.747 ms。
Y2 の build_poly は 73,717.900 ms、実行は 14,750.864 ms。両者の計測区間は異なる。
