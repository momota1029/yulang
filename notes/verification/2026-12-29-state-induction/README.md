# 一定幅の状態変化をまとめる

直線的に変化する引数と状態が同じ停止条件まで進む場合、回数と最後の状態を
整数で求めて最後の読み出しへ進む。対象外の腕、停止点まで届かない歩幅、
数の範囲や深さの検査を通らない場合は既存経路を使う。
[入力](advance.py)ごとに期待値を照合し、有限範囲の組み合わせ 3,549 件も調べた。

10 万段の `state` の準備後は JIT で 29.054 → 0.015、通常版で 32.060 → 0.013。
4,096 段の命令参照は 9,353,817 → 6,239。外の作用を含む `outer-10` の JIT は
5.868 → 6.130、短縮は 7/16 組。時計を挟むと 10 万段でもこの短縮が得られない。
表は同じく時計を含む計測で、[入口の差](../2026-12-29-induction-entry/plan.md)を調べる起点とした。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `state` | 34.995 | 33.664 | — | 7.296 | 5.968 | 10.999 | 15.874 | 58.563 |

## 検査範囲と再現

[計画](plan.md)と[実装の組み合わせ](versions.sh)を参照。
[Induction.lean](Induction.lean) の補題は記載した列や遷移を前提とする。
Rust による形の判定と実行全体の対応は証明の対象外。
`--trust=0`、警告をエラーとする検査と `#print axioms` の結果の和集合は `propext`、`Quot.sound`。
[動的命令数](ir.tsv)は Callgrind の命令参照。前後で [JIT](jit-before-counters.txt) と [通常版](plain-before-counters.txt) の出力と経路の記録を照合し一致。
準備済みの処理の記録は [JIT](jit.txt) と [通常版](plain.txt) に分けた。時間の単位は ms。
[対照の JIT](jit-pairs.txt)、[対照の通常版](plain-pairs.txt) は元のプログラムを含む測定。
対にした各 16 組の中央値を示し、個々の測定を CSV に残した。
時計を挿入した単独プロセスの結果は [JIT](jit-cli.txt) と [通常版](plain-cli.txt) に分けた。
[処理系間の記録](compared/summary.csv) は時計入りのプログラム。C の比較対象はない。
[起動と計時](meter.tsv) は 218 起動相当、合計約 259 秒。共有機上の計測で段階間の絶対時間には時間帯の差も入る。
リポジトリ直下から実行する。`EXAMPLES` は元の比較用プログラムのディレクトリ。

```bash
v=notes/verification
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$v/2026-12-29-state-induction/Induction.lean")
export EXAMPLES
export OCAMLOPT="$(opam var bin --switch=default)/ocamlopt"
bash "$v/2026-12-29-scalar-transfer/replay.sh" 2026-12-29-state-induction
```
