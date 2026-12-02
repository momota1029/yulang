# C588 | 固定 C570 の NoFalseRejection (A) を、元 File の共通入口で証明

## 変更せずに閉じた命題

- ScopedEnumPositiveWireGoal587（固定 blob 003b0281d8c2a14c64365550154facc566696756）: makeEnumPositiveWire588 と checkEnumPositiveWire588 を作った。任意の許容構文、実呼出し、一意の書かれた method、variant operand について、実 File → 同一 Tape の S2/S3 → 完全な enum roster → 選出済みの元親・子の本文と wire をつなぐ。元の独立 SelectsDictionary の辞書をすべて作って受理する。受理は、同じ File/occurrence で戻った report/wire の順序つき全フィールド一致と同値。子の元 ordinal、clause span、元本文、子の候補列を省かない。
- **SurfaceNoFalseRejectionA570（固定 blob aa4f48d98a6b8bb03ccfb81e0ad5bca35bc3e5fc）**: unchanged_surface_no_false_rejection_A_holds で固定の最終命題をそのまま閉じた。実 surfaceRunner588 は共通の lowerAuthoredFile588 を持ち、元 File の実呼出しで variant と recCall を分ける。両枝の maker が使った物理 problem が共通 lower の **同一 Packet** であると証明。元の許容構文と実呼出し以外に、候補表、選ばれた辞書／本文、モデル、成功フラグを呼出側から受けない。
- 健全性: 共通 lower が返した Packet と任意の報告・wire に対し、source branch が true なら元の Scope/Packet/ReadsProblem、独立 Selects/Ids に基づく ExactSelectedReport と ReadsMarks が成り立つ。完全性 (A): 元の独立 SelectsDictionary の任意の正の辞書に対して同じ File の lower、本文、有限 wire が作られ、実 Bool が true。独立な正の選出から method の一意性が従うので、最終命題に一意性を追加していない。
- checkOriginalFile588 は Packet を外から受けず、同じ lower と checker を呼ぶ。元 Scope 外ではこの File 入口は false。Scope 内では一意 method があれば正の結果がなくても lower は Packet を作る。legacy/legacy は既存 check_full_flat のまま、混在した組は false のまま。任意に合成した Packet を sourceBranch 単体で使う場合までの認証は主張しない。

## 元ソースからの適用と再生

- 元 seed と再帰 Keep は以前 C570 の全前提を満たした二例。固定した主命題への両適用に、今回は完成した定理を実際に渡した。共通 File 入口の実行でも、元 [seed::one].show_pack () と [loop 0].keep () は、各自の正確な report/wire で true。where-free の enum [seed::one].keep () もその実 wire では true。この三者の経路を、キャッシュから選出を渡していない。
- seed の親は registry 2 / source 6 / 本文 pack (313–319)、子は ordinal 0 / source 3 / 本文 seed (130–136)、where 269–287。wire は raw [0,1,2]、子 0 matched / 1 mismatch。実 gate で child なし、child slot、where span、child source、本文、辞書 leaf、書込み、子 ordinal、子 mark の順・内容、raw receiver、raw 列、steps、別 occurrence・別 File の **15 個の対照**は全部 false。
- 同じ最終 File 入口で別枝の report を流用した例、enum Keep への再帰 Keep の流用、子・親の重複、元ではない occurrence、子 mark や write の差し替え、再帰 ShowPack はいずれも false。元の両方の重複例と再帰 ShowPack は物理 Packet までは作る。二つの元 role が同じ method を出す例では一意 root を捏造しない。再帰 ShowPack の既存正則解ルーターは実 where に届く一つの K2 probe を返すことも別に確認。新しい File gate が一般の K2 診断を返すとは数えない。

## 保証する範囲と意図的な境界

- 同じ元 File・occurrence で受理される report と wire は一意。受理された元 source wire は receiver が必ず生の row 0、rawAddresses はその同じ problem の全式の ordinal を過不足なく元順に列挙、steps は空。この強さは ReadsProblem の番地の範囲確認だけからは出ない。実 seed に余分な step を一つ加えても独立 ExactSelectedReport / ReadsProblem / ReadsMarks は保存されるが、実 File gate は false になると Lean で示した。任意の独立に読める report/wire の受理 (B) はこの証明で主張しない。
- C570 の小文法（単一 File、出力なし、単項 role、literal where 高々一つ、明示文字列 RHS、独立に SyntaxScope を照合）全域での A。Rust の parser と Lean 文法の全域同値、実 Rust 型付け、一般再帰・K2 診断完全性、body の型付け、関連型書込みを含む G20/G21 一般、旧 C561 の動的 trace の全認証は対象外。旧規則と frozen 命題を変更せず、質問ノートなし。
- 次は監督側の受入照合。C570 設計の S1–S5 対応を固定版でレビューし、今後この入口から先に必要な命題を独立に選ぶ。A を理由に C456/C561 や G04/G07 の signed/dynamic 前提まで埋まったとは扱わない。別の言語意味決定はしない。

## Yulang2 / spec / parser

最新監査枝の旧 X8/X9 を読み直した。exit 0 と any -> {next: never} は現行の正則主要型・検査対象 where と同一の検証ではない。I-114 と §10.21 の正則求解→K2 の順序、§6 の unused、元の物理 endpoint を保持。片方向 RHS の逆辺を作らず、signed 経路を使わない。C572 の元四本の Rust parser 回帰と比べ、現統合の yu-syntax の tree と spec §6/§10 の blob は同一（7cfc444e8460433cf5c08bdd87410fd50e96eaa5 / 56a831b3c71889288250e41eab640d770d172ff4 / 60008e0edd66649f48d9ab387d7892b6037138d0）。以前の回帰は引き継いだが、今回は Rust や Yulang2 の再実行も行っていない。

## 検証と公開

- Lean 4.35.0 eb6cafb7300e8bd5f3037522d8d804f58f02bafc。焦点依存 4793 の source Git blob を公開基点に照合（統合と共通の 4698 は同一、残りは公開済みの work/dots-main 追加分）。基底 12 を再構築。manifest SHA-256 ec8c07340b5bb68deb8a4bc837c66a506c079d2129b532c0c954d6063ed0658c。
- 新規 production 8、専用監査 2 ファイルを lean -j 1 --trust=0 -DwarningAsError=true で検証。30 公理照会は propext / Classical.choice / Quot.sound のみ。穴・新規公理・native_decide・Audit 同士の import はなし。全体 lake build と tools/verify-lean.sh は指示どおり未実行。統合側の合格ではない。
- 両中間公開から別作業パスへ新規コードを再取得し Git blob と本文を照合、基底成果物を再利用して新モジュールを strict 再コンパイル。両監査の出力は先のチェックとバイト一致。ログ SHA-256:
  - 2d1e51e812a12ab3d8e3460e9843399b3da41caba174da6c9b264da9b3508830  logs/Cycle588I114CombinedSurfaceNFR.strict.log
  - cccccb750248c4fa8e990613044415f4d344c0f4f3ef4d3f4d4c5b63e444423d  logs/Cycle588I114EnumFileWire.strict.log
- 16:30 UTC 枠の通知を受けた実開始 2026-12-02T16:25:35.393Z、封緘 2026-12-02T17:15:44.759Z（50.16 分）。前回 C587 は正常終了。最終 ACTIVE、統合 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2306faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9。使用量枠は不明。
- 中間公開 dc89020db5812723f4aaf7b9f8d54fed29d0d661、88d34b02766a8f466384073b553867afe8935d82。work/dots-main のみ 16 差分。既存 Lean は集約 import の追加のみ。integration・spec・Rust・lakefile は未変更。凍結した二命題は blob 同一。試作の重複対照は検査 exit 137 で、公開せず、同じ対照を共通入口の小さな補題と実行で確かめた。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumPositiveWire588.lean e2abd459b49dd37201c480424eb3dcfaff549edd
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumPositiveWireActual588.lean 741800744b21d02a1b5bca06772578c290e42f7e
- lean/Audit/Cycle588I114EnumFileWire.lean 373260ed2f21f65050c6e835e6ff5a187d31fc1f
- notes/design/dots-cycle-588-ordinary-enum-roster.md 28efb0b5b2a017a052e6528e256ce3408e3c725a
- lean/Yulang.lean a9e95efee8c4054a337d27696768e59870f1f707
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerCommon588.lean 9768ad8ea50c1c6a404b440a46c16a94595cc154
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerNFR588.lean 82299b9709639d26c2a7275cb53e72452cac476f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerDomain588.lean ba1a27a043a33d4dc0a3b0fc74da7cf4bc3f1d85
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerActual588.lean bd67385aa82ab03242e4aa117f7745c56373cb7a
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerCanonicalBoundary588.lean e6a6a79b385a876b5dd4723633b2f70d9910a2ea
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRunnerRawAddresses588.lean 0a977d992cf6baf5d8eb6187fa0c661237c8b732
- lean/Audit/Cycle588I114CombinedSurfaceNFR.lean 6971b563d604d39ec89a078eb1d2e6a1c58b1eb3
- notes/design/dots-cycle-588-c570-acceptance-map.md 197c37f6eee900106831fc0579c044b08bed3389
