# 時計を含む処理でも状態の変化をまとめる

[状態変化の検査](../2026-12-29-state-induction/README.md)で単独の呼び出しと
時計を含む呼び出しの差を調べた。作用を使う呼び出しを後に置くだけでも、
手前の読み出しに対し `Only([0])` の許可とその活性化が現れた。
一致する読み書きの許可、連続した活性化、内外の復帰回数を照合し、
最後に通る境界と許可の回数を一緒に伸ばす。途中で拒否される要求や、
区間の対応を確認できない配置は従来の逐次処理へ戻す。

時計を含む `state-100000` の JIT は 31.973033 → 0.001437、通常版は
64.008500 → 0.001515。各処理系の値は次の通り。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `state` | 26.558 | 0.001 | — | 5.577 | 4.065 | 9.895 | 10.115 | 34.906 |

時計の費用が無視できない。各言語で定義した同じ状態の計算を入力とする比較で、
状態をまとめられる構造の有無が違う。一般の効果処理や 1 回の応答費用は比較できない。
外側のフレームを読む前の存在検査は測定後の統合時にも明示した。

## 検査範囲と再現

[計画](plan.md)と[実装の組み合わせ](versions.sh)を参照。
[InductionEntry.lean](InductionEntry.lean) の補題は記載した列や遷移を前提とする。
Rust による形の判定と実行全体の対応は証明の対象外。
`--trust=0`、警告をエラーとする検査と `#print axioms` の結果の和集合は `propext`、`Classical.choice`、`Quot.sound`。
[時計を含む入力と照合](clock.py)では時計の内側の 10 回を採用。
計時の記録は [JIT](jit.txt) と [通常版](plain.txt) に分けた。時間の単位は ms。
[対照の JIT](jit-pairs.txt)、[対照の通常版](plain-pairs.txt) は元のプログラムを含む測定。
対にした各 16 組の中央値を示し、個々の測定を CSV に残した。
[処理系間の記録](compared/summary.csv) は時計入りのプログラム。C の比較対象はない。
[起動と計時](meter.tsv) は 225 起動相当、合計約 113 秒。共有機上の計測で段階間の絶対時間には時間帯の差も入る。
リポジトリ直下から実行する。`EXAMPLES` は元の比較用プログラムのディレクトリ。

```bash
v=notes/verification
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$v/2026-12-29-induction-entry/InductionEntry.lean")
export EXAMPLES
export OCAMLOPT="$(opam var bin --switch=default)/ocamlopt"
bash "$v/2026-12-29-induction-entry/replay.sh"
```
