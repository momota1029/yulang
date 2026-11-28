# cycle 494: open record の実 where、相関した三位置、名前のない中心

道具: ChatGPT（作業モデル名は不明）、Lean 4.35.0、Lake、GitHub。委譲なし。I-100 と C493 完了を再読。既存 G05・G04Entry・入口・言語規則は変更していない。以下は G06 の部分結果で、全体・統合は未完。

## 実際に進んだところ

1. **元の point tail と where。** 任意の C493 受理済み元問題から、実の raw record/int 二行、元可視 index・元宣言 ordinal、既存 capture read を用いて、int を要求する ordered head の読みを構成。literal where の binder は元 record 右辺の論理名のまま。既存 frameWhereKids400 を評価した候補内の要求は、実 clause の位置 0 をパスに足し、その元 role と一つの point capture、出力なしを持つ。clause ID と位置は別物。任意の placement に対して同じ入力。実引数の読みと構成子の既知性は別で、同じ ordinary State の任意の Supported で隔離済み lower に既知 tag はない。古い実 X4 trace は引き続き pending、発行イベントなし、write なし。実宣言二件の対照では二つの異なる元候補が同じ潜在要求を持てるため、要求だけから親の選出を復元しない。
2. **名前が実在する元の三位置。** 任意の一引数・出力なしの元問題について、lower/center/upper それぞれの原 origin・実 record/int 行、root/tail それぞれの実 interval 行、同じ元候補を確認できる場合、親と残部の三極性を一つの capture・同じモデルで読む。実 where 評価は三位置をそのまま保つ。親 lower の raw K2 escape と実 lower tail の rank 隔離は個別の前提。任意の実 Supported の Delayed は元 lower に Knows がないことと同値。中央と上端に実 {} 行があり読めても、下端には移さない。実 fixture の元 root ⟨0,3,6⟩、尾の ⟨2,5,8⟩、実 where パス [61,89,0] と ID 66 を区別した。同じ問題の二つの fitting model で上・中央を保ったまま、下端に非同値な exact empty と width empty が入る。
3. **既知の違う scalar と未知の tail は別。** 任意の元候補・実中心 record 行・同じ field の非 int scalar の根拠に対し、個別の Supported でその実行が backing を持つと、任意の fitting model でその候補の ordered head を排除する。実 scalar row の有限照合は元 origin・field・registry・row ordinal までを読むだけで、出所を作らない。str が実 field、tail は未知、実モデルもある fixture で対照。raw 行を探せても唯一の output owner が未完了なら、その行は Backed ではない。同じ場所に int と別 scalar の両方が読めるときはモデル不整合であり、成功や言語の分類に数えない。
4. **元の両端しかない場合。** 任意の元の二端点・任意の同じ fitting model について、実の両端点 field がともに int なら、中心は同じモデルの record label int (mask [label] center) と観測同値。既存 C423 の required/optional/residual interval も保つ。中心の普通行や residual の論理名を置かない。両端を固定し中心行を置かない実 fixture の二つの fitting model で、mask 後の別 field 99 の有無が変わる。従って両端だけから中心の残部を一意の値として固定できない。この対照では三位置の root/tail interval と下／上の実行は確認でき、中央の原行だけは確認できない。三位置の literal 検査がこの fixture に false でも、実型不一致・不可能と結論しない。

## 定理と照合範囲

- A (LiteralWhereCapture494): literalTailSourceHead494 と checked_candidate_reads_original_literal_tail_source494 は C493 の受理済み raw/roster すべてに対する局所入力健全性。original_literal_tail_source_is_at_most_one_declaration494 は同じ元セル内での同定。候補を一意選択したことではない。
- B (LiteralWhereFrame494, LiteralWhereReadiness494): checked_literal_tail_where_is_original_at_zero494、checked_literal_tail_where_reads_but_is_delayed494 は任意の実 placement/Supported で同じ literal 入力を読む補助。original_tail_where_ready_iff_lower_knows494 と original_tail_where_delayed_iff_lower_unknown494 は任意の Supported について、一引数の lower の知識に関する両向き。
- C (OriginalWhereSpan494, CorrelatedWhere494, CorrelatedWhereFrame494): check_original_raw_where_span_exact494 と check_original_correlated_isolated_tail_exact494 は任意の提示した三位置／元候補／有限 wire について定義した検査条件との iff。階数証明書の必要性や言語拒否完全性ではない。original_where_span_is_correlated_in_the_same_model494 は任意の fitting model で同じ三位置の値と where WhereMeaning を結ぶ。checked_correlated_where_frame_keeps_inputs_and_delays494 は任意の受理済み wire・placement・Supported で現行の named source head の局所入力と遅延を取得。checked_span_tail_has_no_root_K2494 は元 root の raw K2 のみを排除する。
- D (KnownFieldForOpenWhere494, OriginalFieldConflict494): actual_opposite_open_field_excludes_its_named_head494 と checked_scalar_conflict_with_backing_excludes_its_original_candidate_head494 は異なる既知 scalar と、同じ元 field/registry に限った局所否定。独立の Backed と model fit を省略しない。
- E (MaskedWhereCenter494): original_endpoint_int_fields_reassemble_the_masked_center494 は任意の確認済み実両端と model fit の下で、実中心の同一モデル分解。identical_endpoints_do_not_determine_the_center_mask494 は同じ元両端を持つ二モデルについての否定例。実装がこの値を取り出せること・computed lexical tail・選出・辞書の検証ではない。

この raw tail は親 record の実の右辺変数を読むだけである。subtraction 後に残す field の選び方や、隠れた同名 field を raw tail から復活させないという仕様を、この読取りで置き換えてはいない。

全体の未済は任意の tail の独立な source producer/authority、named でない中心からの正しい where 表現、全候補の実 visit/保留/拒否 report と優先順、選出／発行、一般的な record 引き算。G04Entry や G07 に先回りしなかった。質問ノートなし。古い Yulang2 は work/dots-audit の実 X4 を再読。旧構文の記録は record-tail 型注釈に未対応で、今回の保留を実機で再現できない。別の親 role の実 where 成功や runtime spread の観測を、この literal record-type head の根拠にしていない。現仕様 §6.3 と §10.25–28 の範囲内で、Yulang2 実機は今回再実行せず。

## 検証・公開

- A [ef8e21c2e58c](https://github.com/momota1029/yulang/commit/ef8e21c2e58c45196682197b5f902bf95bb3baaf)。公開から読み戻した exact byte で厳格再コンパイル終了 0。5 件、標準公理のみ。ログ SHA-256: 68a3a54f0da740267fcfce5f6a4f338f4a8de590978bfd3388c7b7c2a6ad469e。
  - lean/Yulang/GeneralDeclarativeI65I74LiteralWhereCapture494.lean (f505bce31ef5671c51a749746adb791232f9a41d)
  - lean/Audit/Cycle494I74LiteralWhereCaptureProofs.lean (115c4d9b0db74c55e2ce4baa55154011e1c504ef)
  - notes/design/dots-cycle-494-g06-literal-where.md (ef0c450ceaff8ef05dd7accda5cc043453e6c932)
  - lean/Yulang.lean (35f19fe66e597bf404de5e7be092758633a00e3a)
- B [23ba4acc8539](https://github.com/momota1029/yulang/commit/23ba4acc853946b3fc4c14ac549cb0909aaa06be)。公開から読み戻した exact byte で厳格再コンパイル終了 0。9 件、標準公理のみ。ログ SHA-256: 207c003ad0ad3c978a56c56e25658f15b2164566ac5a272584b6468de904a181。
  - lean/Yulang/GeneralDeclarativeI65I74LiteralWhereFrame494.lean (44626329e631197130e46641b454b4372a3b4ab0)
  - lean/Yulang/GeneralDeclarativeI65I74LiteralWhereReadiness494.lean (f6be3a7cecee4f636c6bff79dab3f66ff1c5bb89)
  - lean/Audit/Cycle494I74LiteralWhereFrameProofs.lean (c868c80f0dbbe8ed0aeb36a54d44e73331b71a91)
  - notes/design/dots-cycle-494-g06-original-where-frame.md (a8047123625208bd0023314e14839ed3ca55772b)
  - notes/design/dots-cycle-494-g06-where-readiness.md (a455af41b0a356a3d5e4d2c31f15b9b83cd51b2c)
  - lean/Yulang.lean (311dd4eee1fa93bc1e545c3a44f37fdc1202bc53)
- C [458a8376cc50](https://github.com/momota1029/yulang/commit/458a8376cc504ccce2fdf3ea9c98242b6428c4ba)。公開から読み戻した exact byte で厳格再コンパイル終了 0。26 件、標準公理のみ。ログ SHA-256: e4e09422fe8c5dce757a086290a6c69b16b774275c09851791b95afb3e3d8694。
  - lean/Yulang/GeneralDeclarativeI65I74OriginalWhereSpan494.lean (4824316abba8724d6ae43a4feb408e5b7bf0964d)
  - lean/Yulang/GeneralDeclarativeI65I74CorrelatedWhere494.lean (268d67b31d5bbdf5edae397d12d75ab37e30eb20)
  - lean/Yulang/GeneralDeclarativeI65I74CorrelatedWhereFrame494.lean (b88b076f1566185343eb9ff18d91f130cf5c1134)
  - lean/Audit/Cycle494I74CorrelatedWhereProofs.lean (bee53a13ac3ec2340755b09caff2db78a4a28b9c)
  - lean/Audit/Cycle494I74CorrelatedWhereExamples.lean (fafa1008b2a4b8588197797b86808caa9ed04d57)
  - notes/design/dots-cycle-494-g06-authored-span.md (66d2bc2febe1f2df1a983d3415feb869fe0bb70b)
  - notes/design/dots-cycle-494-g06-correlated-where.md (6904c57b4354d97d2fe6a7589fdf06f6b23c4803)
  - lean/Yulang.lean (58619d86804b8d2578d851e5beceabe6df0f2887)
- D/E [392debff33df](https://github.com/momota1029/yulang/commit/392debff33df9ba60d2b00998faa43292fb4860b)。公開から読み戻した exact byte で厳格再コンパイル終了 0。18 件、標準公理のみ。ログ SHA-256: fec4d15eaf559e37bdc33eb5bd5e3e8442c776856af4d521bb60d00ab7b2fc86。
  - lean/Yulang/GeneralDeclarativeI65I74KnownFieldForOpenWhere494.lean (05e3da4440859d337b8ce5e493c36441c168ec03)
  - lean/Yulang/GeneralDeclarativeI65I74OriginalFieldConflict494.lean (98ce1873818c2ec1ace4350ba9e123741aa0f6bd)
  - lean/Yulang/GeneralDeclarativeI65I74MaskedWhereCenter494.lean (4927833276a2b4bf6e3508e71e04faeacefbb23d)
  - lean/Audit/Cycle494I74KnownFieldWhereProofs.lean (c50fa04aee0e6204f85eec34b5f0f55aa30560e5)
  - lean/Audit/Cycle494I74KnownFieldWhereExamples.lean (01aea756d5840d9855f869c5dd0340bda312213f)
  - lean/Audit/Cycle494I74MaskedWhereCenter.lean (8ef98f72512863ec297841b80bd0f4b5b7768a78)
  - notes/design/dots-cycle-494-g06-known-field-separation.md (5e8d8858bf0804d08d8c60acab5940390f5e21af)
  - notes/design/dots-cycle-494-g06-unnamed-center.md (12e7299b72a133764ae92e7bae047a7f37e1b394)
  - lean/Yulang.lean (44c7499d970531ee503862e7f46684a110cb38b4)
- 全新規 Lean を依存順に Lean 4.35.0、lean --trust=0 -DwarningAsError=true で終了 0。7 個の個別 Lake --no-cache build --wfail も終了 0: Cycle494I74LiteralWhereCaptureProofs (2 jobs)、Cycle494I74LiteralWhereFrameProofs (2 jobs)、Cycle494I74CorrelatedWhereProofs (2 jobs)、Cycle494I74CorrelatedWhereExamples (3 jobs)、Cycle494I74KnownFieldWhereProofs (2 jobs)、Cycle494I74KnownFieldWhereExamples (4 jobs)、Cycle494I74MaskedWhereCenter (4 jobs)。
- 既存 C414/X4 と C492 境界の現行 byte 再演は 30 件、候補共有・X4 未発行・owner 完了対照の非公開 6 件も終了 0。新規監査の計 58 件と合わせ標準公理のみ。既存ログ SHA-256 8fc6ddb0e762003a04dd0567f3fc67b7e6585d47033ec81beac422c8087d33ee、対照ログ SHA-256 700cee3df1bf0a0638c858e36b36fee2b24c6eec3c5b2726c5e3422cdd8181cb。
- 依存の参照 source: SHA 一致 4671、欠落 0、未同定 0。照合一覧 SHA-256 5e3e480352a2ce936eac64ee187ce7f7a3b0b371c7f32c8e40d6bcafa727d44d。既存の構築済み依存を使用した focused 検査。禁止構成なし。全 lake build と tools/verify-lean.sh は監督役のみで未実行。全体 PASS と統合は未確認。
- 書き込み先 work/dots-main のみ。中央 Audit/README は固定 byte、新規 production を集約 import に追記しただけ。開始 work との差分は報告・心拍を含め 26 パス。
- 実開始 2026-11-28T17:34:25.773Z、権威 dc51fb0613f5df358f1ff4cc86a39dff22981a8b、開始 work e7ce7b45f243181e9fd6788f85c52b5e0ac08c59。開始と10分心拍 1afcd6cabebbdc5bb022fe7b9f90d7d3269244ac / 11d3d8365d3cb051957d7b28f540690ea4040ede。以後は上記各段階、記録時刻 2026-11-28T18:24:26.201Z。使用量枠は不明。

## 削除（I-97/98/99/100）

権威の Lean tree が前周と同じことを再取得で確認。現行の完全 source census 10,732 件の再照合で、候補18旧入口は全て独立 Audit と production module の両方に直接 import が残存。例: WhereSamePhase454 を WhereSamePhaseSource454 と Cycle454I74WhereSamePhase が、HomogeneousClosedEntry459 を EligibleFieldStart461 と Cycle481I74FlatDispatchActual が直接参照。明細一覧 SHA-256 9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1。削除・移し替えは 0。旧入口や固定監査を削らず、新規専用 Audit を使用。
