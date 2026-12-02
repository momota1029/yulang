# C587 | 書かれた enum の候補列を元 Tape から作り、選出と一致させた

## 変更せずに証明した固定命題

- unchanged_surface_enum_root_roster_goal_holds : SurfaceEnumRootRosterGoal586。任意の許容構文、実呼出し、一意の書かれた method role、実 emit、variant operand のもとで、単一の routeWrittenEnum587 が同じ Tape の復元 File・実 S2/S3 を使う。元生 receiver row 0 と enum row 1、実 item slot、同じ enum の物理 constructor key を保つ。caller は registry、候補表、where の解、選出済み body、モデルを渡さない。
- actual_enum_row_retains_its_own_literal_child（健全性／被覆）: 同じ元 role の任意の実 registry 行を元宣言に照合する。元 literal where があれば、**親 ordinal と source の両方**でその receipt を読み、その clause span を保つ。子 role の元行を不一致も含め全順序で持たせる。同名の候補も畳まない。全行を走査してアドレス列を保存し、各元 offer と一致させる。
- actual_written_enum_routes_exactly（健全性と完全性）: 同じ実行経路の positive election が C570 の独立 Selects に対し必要十分。選出なしを言語エラーとは扱わない。元 File が許容構文で実 Tape がある範囲で、一意の method role と variant operand がそろう場合に限って enum roster を返すことも証明。

## 実ソースと実行結果

- 元 [seed::one].show_pack (): raw enum ordinal 1 / slot 43、親 2 (source 6・where byte 269) → 子 0 (source 3)。子列は 0 matched / 1 mismatch。元 seed の全前提に完成した凍結命題を適用した。
- 実 duplicate child: 子列 0 matched / 1 mismatch / 4 matched。親は unsettled、正の選出なし。別の実 duplicate parent: 同じ子 path でも (2,6,269) と (4,9,439) の両親を元順序で保持。どちらも子 0 を持つが、親の正の一意選出なし。親の source を相互に交換した二キーの lookup は両方失敗。
- 選出済み実 stage では、親 pack（元 byte 313–319）と子 seed（130–136）、literal where 269–287 を読み、ReadsProblem と ReadsMarks を両方満たすことを証明。根 2・子 0・receiver 0・全 raw [0,1,2]、子 mark 列 0 matched / 1 mismatch、出力書込み・追加 steps なしを実行確認。両曖昧対照からはこの正の stage packet を作らない。
- where-free の実 enum [seed::one].keep () も別に検証。元 parent 3 (source 8) の kept、子本文なし・子 ordinal なし・子 mark 空。同じ File に別の literal where があっても持ち込まない。これは再帰 operand 版 Keep とは別の例。

## 次の固定段と残り

- ScopedEnumPositiveWireGoal587 を固定。元 File から同じ Tape の real route、両 body、全 raw/mark fields を供給し、独立 positive dictionary のすべてに対して complete、全 field を再読確認する guard と同値になることを要求。seed の実親子辞書は全前提を満たし、この契約を型として適用済み。duplicate child で正の packet ができないことも契約下で適用。**この新しい raw File-level maker/guard の証明自体は次の周**。
- 残りは (1) scope・emit・実 root・body/wire の成功／失敗を一つの File maker に結ぶ exactness、(2) 同じ maker を使う全 field gate と辞書 complete、(3) 実 seed の root/child/body/span/mark を変えた拒否対照。今回できた stage の読み戻しを使う。さらに最終 C570 NFR の二分岐 runner、旧 dynamic trace、一般 G20/G21、Rust は未完。body の所在・本文は保持するが body の型付けを証明したわけではない。質問ノートなし。

## Yulang2 / spec

旧 X8/X9 の実記録（監査ブランチの x-oracle.md）では exit 0 と any -> {next: never}。今回はこの旧挙動を現行 K2 や enum の意味に持ち込まない。I-114、§10.21 の正則主要型と K2 の順序、§6 の unused と実端点、既存の選出規則を変えず、enum では生 RHS の逆辺も signed lane も使わなかった。Yulang2 の新規実機試験はなし。

- 第2段の別パス再現では where-free 実例の最初の実行が exit 137 で終了。先に通過した7ファイルは保持し、残り4ファイルを同じ公開 blob から実行し直してすべて終了0。

## 検証と公開

- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。焦点依存 4770 の source Git blob を公開基点と照合し、そのうち統合側と共通する 4698 は同一、残りは以前の work/dots-main の追加分。厳密ビルドで基底 78 を再構築。manifest SHA-256 b40e3c7dabeb73505e042403d4e7447f062da9a7072f719b2f2ea51168faa54f。
- 新規 production 12、監査 2 ファイルを lean -j 1 --trust=0 -DwarningAsError=true で検証。25 公理照会は propext / Classical.choice / Quot.sound のみ。穴、新規公理、native_decide、Audit 同士の import なし。全体 lake build と tools/verify-lean.sh は未実行。
- 2 回の中間公開から同じ blob を別パスへ再取得し、本文 Git hash と照合、独立した新規モジュール成果物へ同じ strict 再コンパイル（基底 olean 再利用）。二つの監査ログは初回とバイト一致。
  - 9c64cef76582d12f4e440705ff28df307967b51691fb3cc81e760f770b308d22  logs/Cycle587I114EnumWireStage.strict.log
  - b17140a564e775d70ade2285ab320b7472a370c8efd49b1a2aedf81f23371c5f  logs/Cycle587I114ExactEnumRoster.strict.log
- 15:30 UTC 枠、実開始 2026-12-02T15:32:48.517Z、封緘 2026-12-02T16:22:57.121Z（50.14 分）。C586 は完了済み。以前のローカル成果物は環境再開時に保持されていなかったため公開済みの正確な Git tree と照合済みキャッシュから復元した。最終までの ACTIVE を確認。統合 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9。使用量枠は不明。
- 中間公開 3e593fad6d1c371b29fcb0edfbfa6930c2c0c930、2a4b2706d7a9f62011aa15e3cf1f9d69fd4e5be4。work/dots-main のみ 19 差分。集約 import のみ既存 Lean 追記、その他の既存 Lean・integration・spec・Rust・lakefile は不変更。削除なし。
- 後続の固定命題 blob 003b0281d8c2a14c64365550154facc566696756。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRootRoster587.lean f05a4059c3521e975ee5ea8ce5d1d28154a648a7
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRootRosterActual587.lean 25a8f88df54329677c15810fd79ddd9abc5e95db
- lean/Audit/Cycle587I114ExactEnumRoster.lean 81594265f6c7718a0e7b78f0dac858c8caed2a02
- notes/design/dots-cycle-587-ordinary-enum-roster.md 8441e96cf0e9e1a4c5ca5fb4a663764878b4aa0a
- lean/Yulang.lean 49f8d080e134bf670c42c9b13f8c436b521cf2e9
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRouteDomain587.lean 73ceb83752b0074ab755e308e339b29c23993bcb
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRootMarks587.lean 44c7eb648575ddc58ffe0ee72efacadbc5b03316
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumSelectedBody587.lean bf01588f1f958e58ab55e0867dded10c6b4c6e38
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumSelectedChild587.lean 1fa765708c415fe3577f0616902c75f41ddb402c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumStageWire587.lean a05c99d721943bb8921b06290c547a55e5a41add
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumStageWireFields587.lean 177fcfbfbdf36a97d6deb7ef2d0c6c213ccc0365
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumStageWireActual587.lean f1baa5b69a6d59b9f826980ae41ab857fa1292cb
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumWhereFreeActual587.lean 07d923774b1e401090baef985adbf9bd939ad8b4
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumPositiveWireGoal587.lean 003b0281d8c2a14c64365550154facc566696756
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumPositiveWirePremise587.lean c97d14fcfadc259c29966984344ee18f29f5cfcc
- lean/Audit/Cycle587I114EnumWireStage.lean c01693f728d34bda822207520c36727cb04afc12
