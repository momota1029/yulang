# dots cycle 532: G18 の実完了出力を、元の where 位置と現行の許可からだけ読む

## 結論

C443 の G18・I-79・spec §6.3 の **元の有限 source 森と現行の許可一覧が供給される範囲**を Lean 化した。完了した元の出力、書いたまま保持された型つきの行、現行の利用許可の三つを別に読む。どの段でも、同じ型や同じ下端の値だけでは別の場所へ移さない。元の raw K2 があれば最初に拒否する。許可を読めても、それだけで候補を選んだことにはしない。

- `local_G18_scope_with_canonical_original_write_and_existing_current_port532`：任意の供給済み元の有限完了 source、そこでの元 where 位置と出力番号、実入力の位置、現在の許可を対象とする。実際の where 森を番号列で読み、元の B6 行を順序どおり追加した状態での正準位置を計算する。許可一覧がその場所について正確なら、提示された報告が正確・raw-safe・現行許可ありの場合だけ再開する。その同じ書込み後状態のすべての適合モデルで、元の B6 が返した値と受け手の固定先の値が同値。書込み前のモデルや `nativeSyntax` の存在を要求しない。
- `readGrantAsCompletedHead532` は同じ状態の G17 の実完了根拠を返す。保持だけ、許可なし、別の出現位置にはこの根拠を作らない。 `completed_grant_never_substitutes_for_the_old_exact_candidate_and_required_heads532` は、実際の再開を旧 G17/G10 の入口に渡しても、必要な頭の根拠、全候補の照合・選出と signed veto を置き換えないことを示す。
- `nontrivial_where_route_is_strictly_subordinate_to_the_actual_completed_root532` などは、実 where 子または元の support 列から読むのが、供給済みの有限証明の部分であることを示す。深さやノード数は渡された証明のものだけで、solver の停止証明ではない。
- 版番号は呼出し側が与える識別子で、最新状態の完全な順序付き保持行と両方を比べる。版番号が同じでも保持行の順序が変われば通らない。古い許可の行を一覧へ混ぜるだけで現行の許可は増えない。

## 実例と対照

- 旧 C438 の public checker で実際に受理された producer/consumer から、元の occurrence、宣言、B6 出力と物理行を再取得した。旧 witness の Bool を変えない。別の occurrence、別の保持位置、旧版、保持だけの対照は再開しない。現行許可は対照の入力として与え、C438 の受理から発行しない。
- C433 の実二子は、同じ固定先を持つが元の二つの節として別々に読める。元の DFS の書込みは親・先の子・後の子の一回ずつ。元の順序を保った同じ状態に実適合モデルがある。
- 新しい有限の三ノード対照は、二段の実 where パスから、末端の型つき nominal B6 出力を読む。3個の元宣言の `Checked` と利用モード、任意の捕捉に対する二段の局所的な減少を独立に証明した。既存の有限 `stableSchema` を広げず、production 候補探索の代わりに、範囲を明示した元規則の供給例を使った。実際に G17 の完了根拠で開き、許可を外すと開かない。末端が pending の対照では親と中間の実行の記録は変えず、存在しない末端出力を読まない。
- 別の nominal 値を持つモデルは書込み前に適合するが、末端の元の行を追加した後は適合しない。同じ successor には別の実適合モデルがあり、受け手の `nativeSyntax` は none のまま。有限ワイヤ比較の補助検算では、2,048件の独立な変更の組でのカウントとチェックサムが別計算と一致した。これは証明と別の補助検算。

## 残る境界

一般のコンパイラから、任意の有限 source の選出、必要位置と signed authority、現行版識別子・新しい許可を全部生成する主張ではない。raw K2 の判定は供給された元の ordinary グラフを読む。この追加レイヤーは typed 行から raw グラフの新しい版を生成しない。すべての適合モデルでの意味は証明したが、任意の入力での適合モデルの存在は主張しない。G19 は次の境界を設計ノートに分けた。実際の三元入力・元の合流 occurrence・全候補の曖昧性優先と、全適合モデルでの元の出力の矛盾を分ける。意味論の追加の質問なし。

確認済みの版以外の全体 Lake、`tools/verify-lean.sh`、旧 Yulang2 実機は未実行。監督側の統合はこれから。使用量の枠は不明。

## 検証と公開

- 実開始 2026-11-30T07:31:44.979Z。integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時 work/dots-main 18a1f72eac8b55200c81a318c5fdd860ff26d93d。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 開始と10分ごとの心拍読戻し: 0 分 367c50ade5ae40a76887d866a2f6985bad155e89 / 10 分 0917233b3179d45e19315f4714532640cf0fc031 / 20 分 f6e75dae7507d0ea75651765748ab6ea1c1eda1e / 30 分 727dbe825f62a24c29119f29434e10777da53b85 / 40 分 e167ce603301fffadf2b01ea78cee5e12971a2df / 50 分 30ac761a21342564cf54d46ea32e3f7ea7986f3c。
- 43件の保護 blob は不変。差分 31 パス。既存差分は集約 import の追記と心拍だけ。最初の C532 で未公開のローカル名を import した一行は同じ周の f5874b3b73f930d969d91ccf92be88f28d06d8b9 で既存公開集約に訂正した。
- Lean 4.35.0。GitHub から取得した新規 20 本の同一バイト列と 7 専用監査。外部直接 import 11 件は開始時点の公開枝で照合。別出力先で依存順に再コンパイルし、厳格集約と focused lake build --wfail は終了0（8 jobs）、55 公理照会は標準公理のみ。旧 C433/C434/C438/C439 を同一バイト列で再実行、5 本終了0: Cycle433I74StructuralWhereSiblingReceipts 6e4c92224185c6dfd36d66200a9c164e6660afdb (9) / Cycle434I74PendingAssociatedSpec dbe2893676452b1410fd009f31a33dd7011d9aca (18) / Cycle434I74PendingAssociatedRawGraph 89cf178da495d4f04f6ae9b9b1fb5bcc6efbc00f (5) / Cycle438I74CompletedLowerEndToEnd a45334fc6abc41bfd7b016d4781b67bdd16e1401 (7) / Cycle439I74MergedOutputEndToEnd e57ee538b8cd0717a0bbee248bdf0b485bfae3ac (9)。

### 中間公開

- exact-original-current-port: f98de6c5f6c4b274610984f375e373e37606500d
- old-C438-release-controls: 335c5252dd9c6e508fcd3f2556b5c9a205970474
- canonical-path-and-row: d474353ff91c5ac41099ef39733bff45391c851e
- release-to-old-readers: 07a726a2bc771910e72816e58b0e2ff3c688ff58
- checked-two-level-source: 836db9b0b94ec720af90e5d2857be3447cac3ebb
- independent-grant-epochs-and-live-G17: ca30c5807b589e37983545f5a400270d096902ee
- strictly-subordinate-source-and-G19-boundary: 4fe43b0ad4aa46a9f7c330bb17197866086f8604

### 追加ファイル

- lean/Yulang/GeneralDeclarativeI65I74G18OriginalPath532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18TypedPort532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18Wire532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18Read532.lean
- lean/Audit/Cycle532G18OriginalCurrentPort.lean
- notes/design/dots-cycle-532-g18-completed-release.md
- lean/Yulang/GeneralDeclarativeI65I74G18C438Bridge532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18C438Controls532.lean
- lean/Audit/Cycle532G18C438Release.lean
- lean/Yulang/GeneralDeclarativeI65I74G18PathRead532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18Offset532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18CanonicalPort532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18C433Source532.lean
- lean/Audit/Cycle532G18CanonicalPath.lean
- lean/Yulang/GeneralDeclarativeI65I74G18ToG17532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18BeforeElection532.lean
- lean/Audit/Cycle532G18ReleaseToOldReaders.lean
- lean/Yulang/GeneralDeclarativeI65I74G18DeepFixture532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18DeepControls532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18DeepAuthored532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18DeepPending532.lean
- lean/Audit/Cycle532G18DeepCompletedRelease.lean
- lean/Yulang/GeneralDeclarativeI65I74G18EpochControls532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18DeepG17532.lean
- lean/Audit/Cycle532G18EpochAndG17.lean
- lean/Yulang/GeneralDeclarativeI65I74G18Subordinate532.lean
- lean/Yulang/GeneralDeclarativeI65I74G18SubordinateControl532.lean
- lean/Audit/Cycle532G18SubordinateOriginalSource.lean
- notes/design/dots-cycle-532-g19-boundary.md
