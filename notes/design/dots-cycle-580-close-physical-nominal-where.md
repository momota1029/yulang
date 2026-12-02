# C580 | C579 の固定された物理 readback をそのまま閉じる

入力・出力・元の判断・量化子は C579 の `SurfaceNominalWhereGoal579`（`fe95a5a8cacfc79635be496738591d68691ba5ee`）のまま。任意の元 File / call を対象に、C574 tape、C576 の exact typed prefix、C578 の exact static stage を同じ発生元から得て、実行器 `NominalWhere579.read` を witness にする。

- 型付けでは `fromOrigin` の実行式を読み、raw ordinal 0 の実 receiver 式が唯一の nominal 変数を持つことを使う。後ろの式やモデルでその slot を決めない。
- soundness: `whereSeeds` の filterMap が得た親は元 where に一致し、同じ registry ordinal / source の宣言が書かれた role を実 method に結ぶ。certified 旗や選出を読まない。
- completeness: 元 where と親の役割があれば exact stage に同じ where と registry 行が実在する。元 role 名と ordinal の一致から同じ照合が true。線形順にある実 receipt を得て、元位置ごとの一意性で元判断の値と等しいことを示す。
- 実例は既存の元 seed を実行器 witness に適用し、二つの同じ child request の親は registry ordinal を別々に保つ。C561 の動的入力・metadata 解釈、正則再帰の観測・K2、S4 の判定は別。ここで mode を追加しない。
