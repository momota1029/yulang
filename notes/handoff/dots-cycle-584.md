# C584 | 元の where を実行済みの正則解に結び、同じ C583 命題を証明

## C583 の固定命題を変更せず完了

- `unchanged_surface_solved_where_goal_holds` は `SurfaceSolvedWhereGoal583`（blob 0dc21094b0bb2915ca4f6267d33202e135d08978）そのものを証明した。許容範囲の任意の File・Call・元 Tape・元 recursive payload で、一つの実行可能な `scanWrittenSolvedWhere` が**同じ Tape**を実 source solver と実 S3 lexical where 読取りへ渡す。各実 receipt の point が元 item と同じ場合にだけ solved outer layer の field と実 child を読み、既存の観測商込みの `regularAt` を通した上で probe にする。
- 出力から元の receipt を順に射影すると実 S3 の全リストに戻る。任意の probe についてリスト所属と独立な `WrittenProbe` が同値。item と return の別々の slot、実 next の target、return の非空循環、item そのものに物理循環が無いこと、両者の全観測同値を保つ。元の片向きの RHS 制約に逆辺を足していない。誤 point は recognizer が返さない。
- 親の join は子の path ではなく元 registry ordinal と元 source の**両方**。同じ元 ordinal の正しい receipt は一つに決まり、join の成功はリスト所属と元二キー一致に必要十分。実例の ShowPack は (親 ordinal 2、byte 269、item 43 → return 36) の 1 probe、Keep は同じ求解で 0。この二つは Lean の実行版等式を証明。二親版の同一子 path でも元二親の (2,6,269) と (4,9,439) を保持することを実行監査で再確認。二親へ閉じた固定命題も適用した。これらは lexical probes で、role の判定結果ではない。

## 呼出し側の入口へ進めた範囲

- **実 receiver を保つ。** 最初の元 equation から実 list の唯一の item point を読む。任意の元 recursive payload で新たに観測する nominal wrapper は元の独立な receiver slot に対応し、子の元三 node の field と target を変えない。wrapper から payload へは進めるが、そこから wrapper に戻る非空経路は無い。子が循環だからといって receiver 自身を拒否する証明にはしていない。
- **元の親と literal where を結ぶ供給。** 任意の元 S3 row で実 lexical role に一致し元 literal where がある場合、同じ row の元 source/ordinal・実 byte 範囲の receipt が独立な原本関係を満たす。同じ Tape の実 scan からその探査を取得できる。where の無い元親は、別の親の probe を借りられない。これらの補題は候補の選出や動的 trace を仮定または生成しない。
- **次の段を固定（全体は未証明）。** `SurfaceSolvedRootRoutingGoal584` は任意の許容元 recursive call と一意の**書かれた method signature** で、実 S3 の完全な候補順、nominal receiver の非循環、親ごとの正確な局所 mark と優先順位を要求する。未認証は拒否でない。書かれた list 変数の capture はそれ自体で中身を調べず、元 literal where に実際の同一親の probe があって初めてその位置を記録する。拒否候補を 1 個に勝手に丸めず、到達した全位置を残す。
- **前提全体を満たす例と、固定仕様の結果強制。** 元 ShowPack と Keep、および実 where を持つ parent と安全な where-free rival の同居版を用意した。各元ファイルの全前提で同じ次の命題を適用し、実 S3 flags も Lean で照合（ShowPack 元2、Keep 元3、混合版 元2と元4）。その仮定のもとでは ShowPack の元2の子、Keep の元3の where-free 正の結果、混合版で元4が安全でも先に元2の K2 が残ることを証明した。**新しい route は未実装・未証明**なので、実際の role engine が ShowPack を拒否、または Keep を選出したとは数えない。最終 NFR、Rust、既存 C456/C561 への接続、一般パターンや分散・署名付き lane は閉じていない。

## Yulang2

work/dots-audit の `x-oracle.md` X8/X9 を再照合。旧実機の exit 0 は `any -> {next: never}` という観測と旧 where の制約を伴い、今の正則型に対する K2 判定を再現していない。新たな旧実機実行や意味の選択はせず、I-114 と現行 spec §10.21・§6 の実到達/観測商の規則を用いた。

## 次

(1) 同じ Tape から S2/S3/solve/lexical scan を結び、完全な順序の候補を列挙する一つの局所 route を書く。(2) 現行 `ExactStage` の原本 registry と同じ元親の where join・noWhere 補題で、各 mark と最終局所結果が凍結命題に合うことを示す。次の固定命題を証明してから、言語可視の元 role 需要と最終 NFR を接続する。

## 検証

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。前回の公開 Git tree から焦点依存 4,425 個のソースを照合し、新規 production 11・専用監査 2 と合わせた manifest SHA-256 `8c53f649eb7eac37a63f21f13e82c174473f075d36aadd89c365712fca77b444`。すべて `lean -j 1 --trust=0 -DwarningAsError=true` で exit 0。32 の定理の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲のみ。他の Audit を import しない。
- 別ルートで前回の production 14 を前回の固定ソースから再構築し、今回の各中間公開の Lean ファイルは GitHub から再取得して blob ID と本文を合わせ、直接再コンパイルした。監査出力は初回とバイト単位一致。出発点のローカル証跡をそのまま合格扱いせず、公開後も検証した。全体 `lake build` と `tools/verify-lean.sh` は指示どおり未実行。

- 12:30 UTC 枠。記録開始 2026-12-02T12:30:01.827Z。封緘時 2026-12-02T13:20:14.435Z（50.21 分）。前回 C583 正常終了。正本 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9、終了時 ACTIVE。使用量枠は不明。
- 監査出力 SHA-256:
  - Cycle584I114RootRoutingFreeze: e827fcf0d2775949f5c09e87fb75c72d43fb43e985d9139fabf6b212cfc7c821
  - Cycle584I114SameTapeWhere: c9bfe157bde98831a29ccc9a0c6df53cd6d945de05b9ae6249c6f7c97bc768af
- 中間 commit: 5573d0948261221142fc9f06ccc334bad74d9317、f54786b477359f7bf8456e9b5db62d1d396171cf。work/dots-main のみ 18 差分。既存 Lean は集約 import の追加だけ。integration・spec・Rust・lakefile は変更せず、質問ノートなし。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereScan584.lean 00082865f9872b1cb4334e06b6d1bb374b811085
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereExact584.lean 2c0f800969851453441fc1f322efd1e051c9ae60
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereActual584.lean af0c99dbfa1c84a080a11aa881406b96345d944f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereParentLink584.lean f27ae6c6dd9bd1bc00156daaa4645ec80a4eb1b1
- lean/Audit/Cycle584I114SameTapeWhere.lean 367c4d176c03f3578aa5922d14c61e7982aaeca8
- lean/Yulang.lean 1770bb722a1a8d405d7ce39ea146f9ac0e7dc7fa
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedReceiverGraph584.lean 1161a9ef8a39480a57de8650c635886418fa7b0e
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingGoal584.lean 9ac7d8e36f39249be384449a05b7fdbf4b5e6e0e
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingActual584.lean 7f8c04d8a6055e1b8c6d27c9a16dd471308296f9
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingRivals584.lean 03333ed48625f20f98c09639cf2211f8e689e0ef
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingStatic584.lean 1d567ff23c497122bfd61dc2f20067e8bb8d0585
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingExpected584.lean b86cf0c690c62302ef67c65ad0a41ca6640a55e8
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoutingSupply584.lean 92fe1b15b3bc0aa0e8b766a4486bcb6d58c0c4b2
- lean/Audit/Cycle584I114RootRoutingFreeze.lean 681b2e3cd5bcc68d417617467ce877d33cdad27f
- notes/design/dots-cycle-584-solved-where-exact-and-parent-boundary.md 71a08dedb168a1e36a87e61333611e3cfe8ed577
