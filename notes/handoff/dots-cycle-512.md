# dots-main C512: C415 の同値な実験経路の計測と、旧順位検査の型付き境界

## 結果

計測の生ログと再現用ハーネス：[稠密対疎](../design/dots-cycle-512-c415-measurement.md)、[関数共有版](../design/dots-cycle-512-direct-original-escape-packet.md)、[有限ペア表](../design/dots-cycle-512-materialized-original-rank.md)、[段階別](../design/dots-cycle-512-reflexive-graph-trimming.md)、[元 raw も別表にした版](../design/dots-cycle-512-exact-materialized-raw-read.md)。

1. **旧 C415 の結果を比較する基準を固定した。** 任意の既存の C415 問題で、旧稠密 producer と C511 の実在名だけの疎 producer は、再照合後にまったく同じ `Option (VerifiedClosed p)` を返す。単なる真偽ではなく、成功時の元ソースオブジェクトまで同じ。元レコードに孤立した自己等式を一つ足す計測例は、任意の番号で通常モデルを明示的に構成できる。
2. **計測で速い方式と遅い方式を分けた。** 同じ二フィールドの著述例で、長くしたのは孤立名の番号だけ。名の範囲を埋める稠密版は padding 256 で約 4.44 秒、C511 の疎版は約 81 ms（逆順でもほぼ同じ）。C512 の元グラフ関数を共有するだけの案は約 129〜133 ms と逆に遅かった。一方、到達関係を実際の有限ペア表として先に計算し、4箇所で再利用する案は、同時比較で C511 の約 81〜83 ms に対して約 7.7〜8.3 ms。3方式とも疎パケットの全内容、受理・拒否は同じ。Lean 内でこの例を測った値で、実機・実プログラム全体の加速や計算量の上界ではない。
3. **外部照合は保ったまま、実験用の最後の再照合を証明で置き換えられる。** 発見した元ソース、字面の行位置、4箇所それぞれの正しい疎証明から生成した値に限り、最後の replay を待たず、同一の元オブジェクトが検証される。ガードあり版と全パケット・全失敗が等しい。元 raw の実循環と改変した候補番号は依然拒否される。この省略だけでは計測上の一貫した追加加速は見えなかった。既定にも独立の照合器にも変更なし。
4. **型付き残部の二段の差し引きを正確にした。** 全 regular carrier の既存の差し引きは、二つのマスクの連結での一回と型の値そのものが一致する。順序・重複は見える結果を変えない。閉じたソースでは元の行順と最初に見える値、`width` / `exact` の別を維持し、隠れた同名行は復活しない。開いた端にも値として差し引きを適用できるが、閉じた残部の印字は得られない。実 `where` の例では元の位置 21 と発生位置 [61,3,0] の参照はそのままで、見える行が同じ位置 22 で代用できない。二段の表示は元の子引数を置き換えない。
5. **旧順位検査と原 raw 検査の違いは、実際に適合する再帰レコードにもある。** C511 の int を持つ二フィールド形の反例は、record が int 以下という元の制約があるため通常モデルを持たないと証明した。別に、実際の一フィールド record と一ノードの正則再帰値で、通常モデルが存在する一方、元 raw の循環ビットは偽、旧順位の preflight は真である例を構成した。全適合モデルを、参加する4つの名前がその正則値と同値であることとして特徴づけた。これは元 raw と旧証明書の範囲が異なるという結果で、完全な authored C415 の int/str 例でも、K2 の設計変更の根拠でもない。
6. **旧順位の独立なグラフ記述。** 元の片方向の通常境界と、字面の変数等式を双方向に使う混合到達を定義。補った順位用の alias はその相互到達と厳密に同じで、通常適合モデルすべてで元の値の同値を保つ。旧順位証明が存在しないことは、この alias と元の構造行を使った非空の循環の存在に等しい。書かれた自己等式を追加しても、元 raw・旧順位の循環の有無と通常モデルは変わらない。未到着の native source に関する I-103 の遅延判断は変更しない。

公開コードの正規読戻しから代表点を再計測し、自己等式4個は約 379→3.95 ms、非自明な別名4行は約 840→14.6 ms（どちらも既に順位だけを作り置きする実験版と、元 raw まで別に作り置きする版の比較）。両方終了0、同一チェックサム。異なる測定回の値を同一条件と見なさない。

7. **名の最大値と実在名の数を分けた。** 最大名を固定しても、無害な自己等式で名前を増やせば疎表は大きくなる。例では各サイトの5項目から9項目へ。通常モデルと原 raw・旧順位の循環判定は任意個の追加で不変。初回の広い計測は 160 秒制限（終了 124、保持出力なし）のため数値に使わない。

8. **補助グラフだけから自己等式を除く。** 通常モデル、実構造行、相互到達と色を保つため、元の行位置と名前順をそのまま使えばパケットまるごと不変。増えた名前は証明書からは消さない。追加の計測の有無と範囲は設計ノートに明記した。

9. **元 raw の探索も別の表にした。** 実在名が4個増えた制御例では、順位用の表をすでに作り置きする版の約354 msに対して、元 raw と旧順位の両グラフを別々に作り置きすると約3.56 ms。0個・2個でも同傾向。元 raw の探索だけで約353 msだった段階別計測に対応する。任意の問題で元の検証済みソース・パケット全体・拒否は同じで、再帰レコード反例で二つの判定が異なることも保つ。大きい点は新方式だけ測った（32個で約449 ms）ため、その範囲の旧版比は主張しない。

10. **自己等式だけでない制御例。** 元レコードと離れた本物の別名連鎖を加え、一部の長さで元の replay と範囲を確認。これらの辺は自己等式の除去で消えず、この通常モデルも明示できる。4本の制御例で順位のみ作り置きした版は約839 ms、元 raw も別に作り置きした版は約14.9 ms。任意の連結した実ソースに外挿しない。

## 主な確認命題

- `dense_and_actual_name_computed_c415_replays_are_pointwise_identical512`: 任意の既存 C415 問題に対し、どちらの計算結果も同じ元検証済みオブジェクトまたは none。
- `structural_subtraction_composes_by_union_on_every_regular_type512`: 任意の全 regular 値と2つのラベル列に対し、二段の既存の差し引きと連結マスクが等しい。
- `nested_mask_diagnostic_never_substitutes_the_original_named_where_operand512`: 任意の原本・ledger・二つの端・使用位置について、疎な残部診断が通るのは元 where の証明と両端の正確な表示がある場合だけ（かつ十分）。
- `the_genuine_recursive_record_rank_gap_models_are_exactly_the_four_regular_values512`: 明示した4名の元行グラフの通常モデルと、4名すべてが指定正則値と同値である割当が一致。
- `historical_escape_certificate_exists_exactly_without_a_nonempty_mixed_shape_walk512`: 任意の元 raw と site で、旧証明書の存在は元の行を読む非空混合循環が無いことと同値。
- `the_single_shared_original_graph_produces_the_exact_same_entire_C415_wire512`: 任意の既存 C415 問題で、新旧の疎生成結果全体が一致。
- `materialized_original_producer_equals_the_entire_previous_sparse_wire512`: 任意の問題で有限ペア表を作り置きしても、C511 の全疎パケットが定義された値として等しい。
- `the_proved_fused_producer_returns_exactly_the_same_wire_and_rejection_as_the_guarded_one512`: 任意の問題で、証明した構築経路の最終ガードの有無だけを変えても結果が等しい。
- `materializing_both_distinct_graphs_keeps_every_wire_and_every_rejection512`: 任意の既存 C415 問題について、元 raw 探索と旧順位を別に作り置きした producer の Option result が C511 と等しい。
- `trimming_only_reflexive_graph_rows_returns_the_entire_same_original_packet512`: 任意の問題で、元データは完全保持し補助グラフから字面の自己等式だけを外しても橋の出力が厳密に等しい。

## 検証と完全差分

- 固定 integration/m1-final: `581cd039ab71f3b115d881c661076596a314e5c6`。inbox I-103: `77e18978b7bb48194bdd1cf55f293d7849777001`。基点: `d28959aa8e83980fd4ea945796d087299c3331a4`。封印前: `88e604da17b9f5da5008f185c46cb38742b50e2b`。
- `work/dots-main` のみに反映。封印前の完全差分 75 パス、Lean 42 本、独立監査 15 本。取得した Git blob とローカルを照合した後の正規読戻し版から全グループを再検証し、standard-only の公理照会 146 件。凍結 G07 blob、既定検査、統合枝、旧 Audit、raw 優先順位は不変。削除なし。
- Lean 4.35.0、各グループのソース・専門監査と全集約の `--trust=0 -DwarningAsError=true` は終了 0。限定した `lake build --wfail` は 16 ジョブ、終了 0。試験 `lean --run` は上記用途限定。全域 `verify-lean.sh`、全体 Lake、Rust/CI、旧実機、取り込みは今回未実施。使用量は不明。
- 検証した公開グループ（SHA / 公理照会数）:
  - contract: `017a010542c0dcab46b0c9cd1873d9d5fd6e4e9c` / 7
  - masks: `3d3f0ae072e9f1c6dd5555cece3085b109e5c04c` / 13
  - where: `38a38110e8504703389a29e8bda50f92a6827db0` / 5
  - gap: `0997abba2bba73f647930495a043f36d9b05aed8` / 4
  - fullmask: `72fd6c50c54b6a415a17f1125342291ba5b1b93d` / 10
  - regular: `8c08d9621e3d11ab11e19187ebbb909772799c29` / 14
  - hybrid: `cb111a81e64889bf53a5a9931e2d5d4f7b9d8ccf` / 26
  - shared: `0b1cd0ea1471d082d1d3be5de471252d6dc72e52` / 12
  - materialized: `07802b03ab3aa419401ccc70ee25aaba838783d8` / 5
  - padding: `9e5a398fc6eeaba9cf8b3be7433253e2ba789dbf` / 9
  - fusion: `77faad39bd42bcb7d008102a13b40882a0837cf8` / 11
  - growth: `0632f0f29dba671eb88346536264834f03b0d304` / 5
  - trim: `69600f99def5d115ed78be1d1dbcc1eadacf9d58` / 13
  - raw: `bc8a207843a000d4788303e5d555c89e14c45dbb` / 8
  - control: `1a371084b5a01ab576a3c7ece98918c80eacdd8b` / 4
- 稠密比較ログの単独注記: `15a7ec2ea78d7ad2d2357c19cde43d8ec8698bc0`。preview の更なる意味規則を選ばない。質問ノート追加なし。サイクル開始から封印準備まで 50 分。

## 残り

強い計測対象を実際に増やす（自己等式でない typed graph、複数 `where`、元の出力書込みを含まない断片の広さ）。別途、候補を変えずに実運用の呼び出し点とメモリを測る。凍結した G07Goal の反例は存続し、C509/C510 の意味分岐は未決のまま。
