# C566: 実 handoff の差分と対照

`withOrdinary before (centerPair a b)` は raw ordinary atom の末尾に `b <: a`, `a <: b` をこの順で足す。認識した interval/comparison の prefix と Eq/structural の suffix の間に、実 raw ordinal つき二辺が並ぶ。suffix 内の raw ordinal と live slot は不変だが、check 入力の **列挙後の slot** は 2 つずれる。

- `checked_positive_transports_at_pair566`: 古い正の wire を保持される actual slot へ個別に写すと同じ元 request で after の正の wire。両方向の bound list の各 slot も写す。古い数値をそのまま再利用する主張ではない。
- `newly_positive_names_inserted_comparison566`: その元 request に before の正の wire が一つもなかった場合、after のすべての受理 wire が追加比較 slot の少なくとも一つを実際に使う。既存 slot だけなら before に戻せるため。前提を出す安全検査器ではない。
- `actual_original_phase_models_iff566`: 独立 author tape に実在する同じ RHS の二行を読み直して、任意の raw assignment の `Models` を保つ。これだけから raw K2 を保存するとは言わない。
- `OriginalCoverage566`: すべての元 request ordinal で実 unary point が読める。exact marked edge list の別順序は「正の wire が存在する根」を変えないが、数値 wire そのものは座標依存。
- 新しい `Fixture566` は古い C453 の元 list header の形を使うが、raw 行は `variant 33` であり古い nominal ケースを closed ordinary に算入しない。独立 author tape の raw ordinals 3,4、元 child 0,1 の中心 1,6 に同じ RHS、root 6 の before での非 Alias・非 K2 と、実 after での strict return をカーネルで照合。両端に同一の明示 raw model があり `Models` 全体も保存。before で正だった元 child 0 は古い数値 slot をそのまま流すと受理されないが、実写像で受理。片方向だけ・逆順・構造無し・別の元子・範囲外を拒否。別の raw reader 対照でまったく同じ比較の raw ordinal の重複保存、Eq の両向き、孤立左辺、重複 record ラベルの実 live slot、ordinary の外の nominal payload 除外を確認。

これは新しい source 全域や `FitsFull` モデル存在ではない。証明用例は構造 variant の旧 Yulang2 parser 実機が動いた証拠ではない。既存仕様を広げずモデルごとの経路／共通経路の議論は開始していない。
