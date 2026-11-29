# G06: 元の両端の int から名前なしの中心を観測する (cycle 494 E)

元の下端・上端に実 record origin と普通行があり、両端の field が実 int 行であれば、任意の一つの fitting model で中心の required/optional field はともに int と観測同値になる。既存 C330 の field 観測による reassembly を使い、中心は同じモデル内の `record label int (mask [label] center)` と観測同値。実中心行も lexical な残部の論理名も仮定しない。mask の両端での境界は C423 から保存する。

これはモデルの値についての構造分解で、where が発行できる named child の証明ではない。両端が固定の実例でも中心の mask が別のモデルで異なり得る。したがって一つの値への default や lower/upper の片側で center を埋めない。一般の record 引き算・閉じた残部・権威・選出には手を出さない。
