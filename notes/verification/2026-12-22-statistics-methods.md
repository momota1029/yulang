# 統計の既定メソッドと入力・分布の role

[前回の関数群](2026-12-22-statistics.md)から、[数値列とモデルのメソッド](../../lib/std/stats/methods.yu)
と[分布の値](../../lib/std/stats/laws.yu)を分けた。
`use std::stats::methods::*` と `use std::stats::laws::*` は独立した入口である。
既定の prelude には追加しない。関数の引数順、返り値のレコード、乱数列を変更しない。

## 核での扱い

[仕様 §6.1–4](../../spec/06-roles.md) と [§10.14](../../spec/10-inference-core.md)、
[統合設計](../design/2026-12-15-unified-inference.md) §6、§8 以降の範囲に従う。
既知のレコードの欄と固有メソッド、role の探索をそのまま使う。
列・モデルに対する既定本体は[無条件の総称 impl](../design/2026-12-19-role-default-methods.md)で
既存の関数を適用する。新しい名前探索、型推論、評価規則は導入していない。
`Observations` の件数と添字アクセスには、実際の受け手に応じて辞書を選ぶ。
`ContinuousLaw` と `CountLaw` の通常引数はそれぞれ実数と整数。既定の分布はパラメータを
部分適用した四つのクロージャを保持する。[RoleAtUse](../../lean/Yulang/RoleAtUse.lean) と
[RoleDictionaries](../../lean/Yulang/RoleDictionaries.lean) は選択と辞書構築の条件を扱う。

[StatisticsMethods.lean](../../lean/Yulang/StatisticsMethods.lean) は、辞書を選んだ後の純粋な計算を対象とする。
`lake build --wfail Yulang.StatisticsMethods` と、`lake env lean --trust=0` による
[四つの公理出力](../../lean/Audit.lean)の個別検査を行った。

| 定理 | 検査した主張 | 公理 |
| --- | --- | --- |
| `listValues` | 任意のリストと要素変換で、長さと有効な添字から読んだ列は変換後の列に等しい | `propext`、`Quot.sound` |
| `stream` | 任意の辞書・入力・更新・初期状態で、添字を順に畳んだ状態と列を作ってから畳んだ状態が一致する | `propext` |
| `inverse` | 任意の状態遷移・分位点関数・初期状態・回数で、各回の値の変換と列全体の写像が最終状態も含めて一致する | `propext` |
| `continueDraw` | 同じ遷移と分位点関数で `m+n` 回の抽出と、`m` 回目の状態から `n` 回再開した抽出が一致する | `propext` |

添字範囲での読み出しは全域と仮定する。ソースからの辞書選択、Rust への対応、浮動小数点の精度、
乱数の独立性、逆関数による抽出の分布は上の主張に含まれない。

## 実行による検査

- `cargo test --locked -p yu-core --features syntax --test script_stats methods:: -- --test-threads=2`
  で [6 ケース](../../crates/yu-core/tests/script_stats/methods.rs)を検査した。
  呼出し側の同名の関数、自作の列の再利用、既知の欄、表からの推定、自作の離散分布、
  右裾の小さい区間確率、不正な入力を含む。
- [check_methods.py](../../tools/stats/check_methods.py) はメソッド名をソースから集め、
  独立に記述した関数呼び出しと出力を比較する。初回は 163 名。
  [check_guide.py](../../tools/stats/check_guide.py) は値と型・role の名前を分けて一覧と照合し、
  全公開値の参照をまとめたプログラムと各例を実行する。
- [SciPy の連続分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.norm.html)
  と[離散分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.poisson.html)
  の固定パラメータでの操作を参照した。[frozen_laws](../../tools/stats/check_distributions.py)
  では 17 分布の密度または質量・両側の累積確率・分位点 2 点・区間確率と、右裾の区間 2 件を照合した。
  `between lo hi` は離散分布でも左端を含まない。
