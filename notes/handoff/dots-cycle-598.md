# C598 | 案2 S2：元の呼出しから書込み前の普通制約と予約枠を作る

## 固定命題と実際の正例

`ScopedS2OrdinarySourceLowering598` を固定しました。どのバイト列 b・ファイル f・元の文番号 q・呼出し c についても、`AuthoredFile b f` と `CallAt f q c` があれば、b と q だけを読む `lowerOriginal` が普通の制約と別の出力予約を返し、その値が `ExactPrefix f q c` を満たす、という命題です。表・推論 Packet・候補の一意性・適合モデル・出力の一致は前提にありません。この周では固定命題全体の証明は宣言していません。

実パーサーが読んだ 523 バイトの seed 正例で前提二つを同時に証明し、固定命題をその正例へ実際に適用する補題を書きました。それとは別に、その元バイトだけから、独立に記録した普通の3行・区間辺1本・出力予約4件と、`ExactPrefix` の全条件を満たすことも証明しました。I-116 の既存参照における選出後の正例でもあります。where の出力予約は元文番号7・impl 番号2・変数番号63・生範囲 314..317（先行空白を含む `'r`）。適用例の前提に成功済みの推論は入れていません。

## この周で証明したこと

- `lowerOriginal_iff_exact_original_ingress` と `original_call_alone_produces_the_prewriting_prefix`：受理は、同じ元バイトの S1 復元と q 番の実 call からその prefix を作ったことと同値。任意の正準元ファイル中の実 call には prefix があり、非 call・欠落位置は入力として通しません。曖昧や選出後不一致は、普通の prefix を作る段では拒否しません。
- `ordinary_origins_implement_independent_original_order` と `logical_equations_implement_independent_original_order`：任意の復元済み元ファイルについて、普通行の順番は list receiver、実 enum に由来する item（該当時）、元ファイル順の recursive RHS。走査版は C594 I-116 の文番号での独立参照と全列が一致。各由来は元文の生バイトまで戻せます。
- `ordinary_edges_match_written_one_way_recursion_and_item_aliases` と `interval_edges_implement_independent_full_original_order`：区間辺は元の RHS→return の一辺（逆向きなし）、および現在の call が実際に指す以前の recursive return と item の二方向。どの辺が入るかだけでなく全列の順序を照合。後ろに書いた recursive 文は自分の RHS 行を持ち得ますが、現在の call の別名にはなりません。
- `original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps`：任意の受理で receiver は raw 行0、方程式と区間の両アドレス列はそれぞれ正確な連番、書込み前の steps は空。論理変数番号と raw 行のアドレスは別です。`checkPrefix` は元バイトと位置から再計算し、アドレスの欠落・移動や step の前置きを拒みます。
- `every_lowered_reservation_reads_a_real_slice_of_its_own_original_owner`、`authored_output_reservation_numbers_are_pairwise_distinct`、`accepted_original_lowering_has_disjoint_output_and_ordinary_coordinates`：impl RHS と where RHS を元の物理位置と種別で区別し、余分・欠落なしの元順を保ちます。どの予約番号も、receiver・item・return・RHS の枠と重ならず、普通方程式の中の変数にも区間辺の両端にも現れません。これは**元ソース上の予約**で、選出された複数の適用が実際に書き込む枠の新鮮さではありません。
- `two_original_files_with_the_same_ordinary_shape_have_the_same_logical_prefix`：二つの正準元ファイルで同じ q の実 call の operand と普通の元文の形（文位置ごとの enum 名・タグ、recursive 名・フィールド）が同じなら、普通の方程式・区間辺・両アドレスの全列が同一で、両方の事前 steps が空。関連型の綴りや個々の物理範囲を同一視はしません。同幅 `rose → jade` では同じ親・子の候補番号の後でだけ既存参照が不一致になり、普通 prefix は同じでも完全証拠の差し替えは拒否しました。
- 異幅の `rose → azure` でも同じ一般命題を実例に適用。論理的な普通制約とアドレスは全て同じ一方、where RHS の生範囲は 314..319 から 314..320、後ろの call の範囲は 506..526 から 507..527 に移動。予約番号63は同じですが、古い完全 prefix は拒否しました。逆に、同幅で無関係なメソッド本体の文字列だけを変えた実例では、同じ普通 prefix を受理します。この検査はファイル全体の同一性を証明するものではなく、元バイトを読み直して普通の射影と必要な予約範囲を検査します。

## 検証と反映

- 統合先 `c86329001bf87fb3d9283efadb07f925c7b97124`。I-115/I-116 継続、全面 STOP なし。C597 の作業版 `d5ea9e96e5ea1a858639acf67746dc281324bd34` から開始。書込み先は `work/dots-main` のみ。旧 Lean は変更なし、集約の追記のみ、Rust 本体・仕様・計画は未変更。
- 公式 Lean 4.35.0、`lean -j 1 --trust=0 -DwarningAsError=true`。前段の 4,405 blob と C597 の追加 14 blob を再照合。新規の主要14モジュールと生成テストデータ1モジュールは、Gitから取得したソースで独立に再検証。66宣言（標準公理のみ61、依存公理なし5）と公開登録を照合。 全 Lake / `verify-lean` は実行していません。
- 公式 Rust/Cargo 1.100.1。統合の固定187 blob から凍結された実パーサーを別に再ビルド。38ファイル（21,262バイト）の実 call 41箇所、普通行122・区間辺79・予約172の全内容が一致。改変738件、非 call／欠落位置82件を拒否。さらに同幅比較2本も、独立した Rust の記録で元バイトと位置を確認。GitHub B から照合した40入力でも CST → Python の独立期待値 → Lean の再照合が一致。
- 途中 A `3c140f4ed0df907dfcc0521d80101767a9f5ffcc`（5モジュール別ビルド）、B `adc634e00743274feb9183be23b4f39ad3d1c9f1`（11主要モジュール＋試験データ1を独立再ビルド、監査・型・41 call の出力一致、成果・集約67パスの正確な読戻し）、C `f4f2601d51a4be9d822f1784bbf8213144352c4b`（別ビルドしたB上で辺順・射影の2モジュールを再検証、監査・型・本体変更対照も一致）、D `89fd1d00f4a7cd5069ef58d9d73ee5be8402e327`（C上で異幅正例を別ビルドし、監査と型の出力を照合）。
- 最終の反映対象は、心拍・報告・検証資料を含む101パスです。
- [設計](../design/dots-cycle-598-s2-ordinary-prefix.md) · [再現方法](verification/c598/README.md) · [公理監査B](verification/c598/lean-audit.txt) · [公理監査C](verification/c598/edge-shape-audit.txt) · [異幅対照の監査](verification/c598/width-audit.txt) · [公開ソースの固定値](verification/c598/new-lean-blob-pins.json) · [対照と比較件数](verification/c598/results.json)。

未採用の試行: A の最初の別ビルド用スクリプトは並列待ちの引数違いで失敗しました。修正後に A を新たにビルドしました。具象例を直接大きなバイト列の簡約で証明する初期版は時間制限（124）・中断（130）があり、文字列の共通部・元範囲・実パーサー記録に分けて厳格検証し直しました。失敗した試行は合格件数に含めていません。

## 残り

次周は同じ命題を変更せず、今回個別に示した書面順・アドレス・元からの予約を同じ値に合成して一般の S2 条件を示す。後続の S3 は `typedDecl` / `typedWhere` の実際の証拠を扱います。候補・主要型の求解と K2、選出後の実書込み・モデル・release、一般の Rust パーサーとの同値はこの周では証明していません。質問ノートなし、使用量の残枠不明。

開始 2026-12-03T02:27:33.930564Z。封緘時点の経過 51.02 分。
