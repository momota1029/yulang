# 範囲ループ内で複数の配列を読み書きする

[調査](../2026-12-29-stable-order/README.md)と[計画](plan.md)。
検査済みの短い範囲ループが、最大 4 列の整数・実数・真偽値のリスト、
整数の遅延列、添字を経由した読み出し、実数の比較を扱う。
分岐済みの真偽値を同じ経路で再検査したときは、実際に進める側だけを展開する。
上限は従来の 256 ステップ、分岐の深さ 12 のまま。配列の数で経路は複製しない。

## 位置と書き込み

- 計画が持つのは変数の場所、種類、書き込みの有無。毎回、現在の参照先を引き、
  同じ位置が複数の入力に現れる場合は汎用の実行に戻る。書き込み時は既存の
  コピーオンライトに従う。遅延列は最初の有効な書き込みで実体を作る。
- 各反復で許す添字付き代入は 1 回で、以降は配列を読まない。
  途中で中断する場合、今回の添字付き代入とスカラー変数の更新は両方とも残さず、
  元の反復の先頭から実行する。配列の境界検査はそれぞれの長さで行う。
- [Columns.lean](Columns.lean) は独立した場所の読み出し、代入可能な添字、
  遅延列の添字値の補題。Lean 4.35.0 で `--trust=0`、公理は `propext` と
  `Quot.sound` の範囲。Rust のアドレス操作、型判定、ループの抽出までの証明はない。
- [回帰](../../../crates/yu-core/tests/cps_runtime/local_loops.rs)には別名での再入、
  旧値の保存、途中の出力、先頭を外した範囲を含めた。
  [変更前](joint-counters.txt)と[変更後](columns-counters.txt)の先頭 4 行がその順での
  テスト名 `indexed_reads`、`a_failed_iteration`、`cached_indexed`、`range_suffix` に対応する。
  `315` 回で中断するケースでは 316 個目の代入を 2 度行わない。

## 結果

[全標本](columns.csv)、[中央値・範囲と対の差](columns.txt)。単位は ms。
入力準備後、結果の構築までを計時し、出力は全要素を照合した。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、JIT 無効。
各組は ABBA または BAAB の 2 回ずつの平均。予熱 2 組の後、各順序 6 組ずつを
混ぜて 12 組。再標本化は連続した 4 組を単位にした参考値で、元の単位は 3 個しかない。

| 処理 | 長さ | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 添字の並べ替え | 1,024 | 8.283 | 0.721 | −91.29% | 12/12 |
| 添字の並べ替え | 8,192 | 93.019 | 7.747 | −91.67% | 12/12 |
| 入力検査 | 8,192 | 0.003 | 0.003 | −2.52% | 6/12 |
| 値の並べ替え | 8,192 | 87.532 | 7.193 | −91.78% | 12/12 |
| 中央値 | 8,192 | 85.467 | 7.370 | −91.38% | 12/12 |
| 平均順位 | 8,192 | 102.667 | 11.358 | −88.94% | 12/12 |

マージの仕事量は同じ O(n log n)。1,024 件では `local_steps` が 0 から 10,240 になり、
[総 Ir](ir.tsv) は 95,059,103 から 7,330,241 へ減った。
[関数別](columns-ir.tsv)では `cell` が 12,853,710 から 11,838 に減り、
残りの 97.75% を範囲ループの実行自体が占める。
64 件のリストではこの経路が選ばれず、入力検査にも実時間の差を見いだせない。
[計時](meter.tsv)は 15 起動、43.79 秒。

## 再現

[構成の復元](versions.sh)で、先行調査の比較元にこの変更の実装だけを載せる。
標準ライブラリを固定し、別途行った添字集計の変更とは分けた。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-indexed-loops
s=$v/2026-12-29-stable-order
p=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$p/build.sh" "$w" joint columns
cd "$w/joint"
ulimit -s 65536
args=(arg-1024 arg-8192 checked-8192 arrange-8192 center-8192 positions-8192)
taskset -c 6-8 nice -n9 python3 -B "$s/compare.py" 12 "$w/joint-rlib" "$w/columns-rlib" "${args[@]}" > "$w/columns.csv"
python3 -B "$s/compare.py" 12 "$w/columns.csv"
mkdir "$w/ir"
python3 -B "$s/ordering.py" --inputs "$w/ir" 1024 arg checked
bash "$s/counters.sh" "$w/count" "$w/columns-rlib" "$w/ir/arg.yu"
bash "$p/ir.sh" "$w/columns-rlib" "$w/ir" arg checked
python3 -B "$s/exclusive.py" "$w/ir/"{arg,checked}.cg
```
