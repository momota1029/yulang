# dots cycle 510: 元の候補・where・書込みを、選出結果を渡さずに再構成

予定開始 2026-11-29 09:30 UTC。通知は 09:30:34 ごろ。統合元 581cd039ab71f3b115d881c661076596a314e5c6、開始前の検証済み作業先端 254f76d0a9355c8306d4e250308135d6c9dfb5e5。常設手順・I-103・C509 報告・元の G07 を再読した。前周期は正常終了、全面 STOP なし。C508 の固定命題、C507 の供給命題と G04〜G06、既定の解決、raw K2 は変更なし。

## 中心だけでは元の where を復元できない

C506 の正の探索を元の request と候補表に結び直すと、C509 の実親で中心 51,52,21 は取れた。しかし残部 binder の読みは (0,21,0) になり、元の (21,21,21) と違う。同じ役・同じ occurrence でも bound 名が違う子を、元の子には付け替えない。Lean では元の実捕捉を中心だけで代用できないことと、別の完全な要求を同じ表位置で読めないことを確かめた。C506 の正の存在定理は正しく、元の名前の保持を主張していなかった。

## 元の source 名を使う場合にできたこと

- **補助（元の候補と捕捉）**: 任意の可視候補テープで、正の項目を読みながら物理順を保つ。待機・不一致を飛ばして番号を振り直さない。raw 根が安全で、保留がなく、正が唯一なら、元の authored ordinal と ordered 捕捉の全座標から元フレームを組み立てる。証明: *positioned_hits_project_to_the_entire_original_live_scan510*、*built_ordered_frames_have_exact_original_origin_and_placement510*。
- **局所完全性（独立の物理入力行つき）**: 各元の要求、可視と元の ordinal、binder の有限表を照合。重複・欠落・別要求を受けず、正の再照合はその三座標を使い、目当ての名前が無いとき探索し直して別名を補わない。その他の段には本物の型付き理由が必要。*pinned_head_result_is_exact_for_original_source_triple_function510*。native の旧 rigid miss は宣言済み mode と下端の実 origin の一意な物理位置から完全に再生できる。別の物理位置にも根拠があればこの証明書は出ない。*native_rival_search_is_complete_only_for_the_old_positive_miss_relation510*。
- **健全性・局所完全性（有限な where と書込み）**: 実子の occurrence が一段伸びるので、有限の原入力表だけで必要な訪問の深さが計算できる。root から達する全要求に一意の元イベントがある場合ちょうど計画が得られる。全要求が一意の表では、以前の受理済みの訪問列を全位置で同一に再構成する。端点・名前の証拠を同じ旧判定に通すと、同じ報告、同じ順序・出所の型付き行、その三 Nat 欄の正準な符号を返す。C509 の親子から、選出テープ、フレーム、出力、訪問列、報告、深さを先に与えず、元の書込み先 89 を実データで再現。*finite_table_planner_has_a_result_exactly_when_original_requests_are_closed510*、*old_accepted_proposal_is_rebuilt_with_identical_report_and_rows510*。
- **健全性の時点**: 今回の producer は状態を更新しない。元の行を適用した後の全適合モデルで同じ報告の意味が成り立つ。適用前のモデルや、適用後のモデルの一般的な存在は主張しない。*proposal_at_derived_bound_preserves_the_postwrite_theorem510*。C509 の時点の質問に答えが出たとはみなさない。

## 独立したソース経路と限界

- C360 の実際の既存 preparation から同じ lexical 三座標と where の引数・出力先・元位置を読む。元の要求・宣言位置・入力 binder と preparation 全体の現在状態での文字通りの保持が条件。実子の古い preparation は (53,21,54) を作り、それが未反映の旧状態には戻せないことも確認。*actual_prepared_where_occurrences_and_whole_demands_are_kept510*。これで初期 allocation spans の自動発見を証明したわけではない。
- 既に本物の C381 単項 join の場合も、実 C402 コンパイラフレームを再読し、同じ中心10を持つ二つの区間 (61,10,62),(63,10,64) を区別する。B6 の正しい元 RHS があるときは、同じ物理的訪問計画に乗り、実例では元ターゲット60に出力する。古い body の書込みだけでは B6 の不足を埋めない。*original_mixed_visit_plan_replays_without_switching_any_authored_lanes510*。
- **残る範囲**: C415 が既に受理する単一レコードの「尾だけを where に使う」証拠では、現行の一般フレームが要求する保守的下降条件は得られない。C415 の正確な報告と健全性はそのままで、それを誤って言語の拒否にしない。*exact_legacy_residual_selection_coexists_with_unavailable_generic_frame510*。元の allocation/候補分類の出所がそろわない一般ケース、待機理由の総生成、C415 と一般経路を一つの新しい大域命題に合わせることは未完。固定 G07 は反証済みのまま。

## Yulang2・仕様との照合

spec 6.3 の呼出し側の可視性、実レコードからの引き算、元の名前と where の順序、兄弟安定化前の保留を確認。現段階の位置順は物理的な証拠順で、言語の兄弟順依存を足していない。旧 work/dots-audit の X3/X4 はレコード head／open tail を意図どおり実機で表せないため、今回の G07 の一致証拠には数えない。新しい Rust 実機や CI は回していない。新たな仕様選択や質問ノートはない。C509 の質問ノートを残す。

## 次に検討する箇所

1. C415 を明示した別 lane としたまま、本物の一般候補・元 placement の供給境界に接続する。
2. 供給された initial spans と実 source occurrence の対応を閉じ、未解決の候補を任意の fallback にしない。
3. 元型への意味を与える時点は、仕様の決定後にのみ入口へ組み込む。

## 検証・公開

- 位置付き候補: `dbe2e59c8c446cb1fb707950eeb08f43038b0738`
- 実ソースの正候補と中心の限界: `2b7d1d3bc214af49cc15d0a8727ee34cb159df96`
- 物理三座標を固定: `ea924fdb7779dd9c47461042d0ceb7da7771be40`
- 実 native rival: `792387fd4aebd427fc36ad6aad79237565883ed6`
- 訪問と元報告の生成: `bbe0590344149c418f35ce882606309d6c11b255`
- 旧 preparation の読み戻し: `4fe6cb415936f53aa45e6be52d1a3d997f7851d4`
- 有限表からの深さ: `b80e95c09973a1629f3e2117c50506dece32e953`
- 既存 authored join: `a47c6cf49e3d19c553d1953f490b92799687140b`
- タグ付き物理表: `d3fde8edb6696bd748f3b65f44f942f35b4dd8ee`
- 旧受理済みの報告再生成: `418df5881e872b876fda6d2a0f66a87a1ba65e6c`
- 旧 C415 の範囲: `309aa381e409d5498c7617bd3a65b06b826d440b`

- 公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` で新 source と独立 Audit を `--trust=0 -DwarningAsError=true` で検証。公開区分 11 件すべてを、GitHub から読み戻した blob と SHA が一致する入力から再実行し、全て終了 0。112 宣言の依存は標準 3 公理の範囲のみ。Audit 同士の import はなし。
- 全新規 import の厳格な集約検査は終了 0。focused `lake build --wfail` は新規 Audit 11 対象、12 jobs、終了 0。古い依存の検証済みキャッシュを再利用し、新規対象を再実行した。全体の Lake／`tools/verify-lean.sh` は実行していない。使用量は不明。
- `work/dots-main` のみ、非 force・期待先端照合。報告追加前で 59 パス（production 34、独立監査 11、設計 12、追記のみの集約 import、心拍）。固定 G07 の blob `d634582d5954faf69236e14b1df1ea2c2b2734c2` と既存宣言は変更なし。削除なし。
- 最終報告公開開始 2026-11-29T10:20:15.981Z（予定開始から 50 分）。
