# C585 | 固定した正則求解後の root routing を閉じ、元の選出と本体に接続

## 変更しない C584 命題を証明

- `unchanged_surface_solved_root_routing_goal_holds` は元の `SurfaceSolvedRootRoutingGoal584`（blob `9ac7d8e36f39249be384449a05b7fdbf4b5e6e0e`）そのものを閉じた。任意の許容元 recursive call、実 Tape、書かれた一意の method signature について、同じ Tape で S2、S3、実正則推論、元 where の読取り、nominal receiver の確認を実行する。元 registry ordinal と source を順序ごと保ち、未認証・剛直な named 不一致・where-free capture・実 where 到達を区別する。呼出側から選抜済み候補やモデル、今後の trace を渡していない。健全性／完全性はこの局所ルーティングの範囲。
- 元の名目 list receiver は子へ進めるが、receiver 自身は循環上に無い。変数 capture そのものは payload を調べず、実 literal where だけを元 ordinal と元 source の両方で連結する。片向きの生 RHS 制約へ逆辺を追加せず、K2 は C583 の正則な主要解の観測に対して読む。reach 一覧の所属は独立 `WrittenProbe` と同値。二親が同一 child path を持っても両方の元位置が宣言順に残る。実 method role が一意でない場合と本物の enum operand は、この再帰ルートの対象外であり、それ自体を拒否とは扱わない。

## 独立な選出・元本体まで

- `every_written_stage_entry_is_certified` は、任意の許容構文と正確な S3 row について、実元 metadata の constructor/role、元 head と where を使い、既存の認証器が肯定することを示す。宣言分類を捏造せず、子のスコープと下降（元 list 変数を一度使う）も実データから確認。任意の外部入力や本体の型付けを認証するのではない。
- `exact_independent_election_iff_computed_recursive_route` では、候補順を旧 C570 の独立な `rootOffers` と合わせ、任意の正しい独立選出が、かつその場合に限り同じ where-free 元 ordinal を実ルートが返す。旧 unsettled は K2 の証拠にしていない。実 reached K2 とは別に、両方が同じケースで独立な正の選出を与えないことを示す。
- `every_positive_recursive_source_dictionary_gets_its_original_body` はこの再帰断片の任意の独立な正の辞書について、元 File から Tape、S2/S3、実ルートと所在つき本体を計算でき、選んだ元 body の全文・byte・宣言 ordinal と辞書が一致し、子も書込みも空であることを示す。補助の有限 wire は同じ stage に対して `ReadsProblem` と `ReadsMarks` を満たす。出力型付け・評価・最終 NFR の完成ではない。

## 実例

- 元 `[loop 0].show_pack ()`: 元親 ordinal 2、source 6、where byte 269、item 43 → return 36 の到達。元 `[loop 0].keep ()`: 元 ordinal 3 が where-free の唯一の正の結果、子はなし。元本体は source 8、byte 402–408、値は `kept`。同居版は安全な元 ordinal 4 を保持しても元 ordinal 2 の到達は消えない。二つとも where を持つ実版では元 2/4 の二つを宣言順に保持（byte 269/439、同じ item 47 → return 40）。
- 三つの実例へ凍結命題を実際に適用した Lean 証明に加え、上の数値は実関数の `#eval` で再生。巨大な直接 reduce の試行は時間・メモリ制限で止まったため、その試行は合格としていない。

## 次の固定段（全体は未証明）

- `ScopedRecursivePositiveWireGoal585` は元 File と occurrence のみから正の再帰 packet・本体 report・wire を作り、外から渡された report/wire を**全フィールド**で照合する境界。独立な元入力・元階層・選出・mark・全原本 equation ordinal・receiver 0・子、書込み、余分な step が無いことを要求する。実 Keep の全前提と固定命題への適用、余分な write/step の拒否、実 ShowPack を正の packet にしないことを、固定契約のもとで Lean 確認した。
- 既存の比較補助 `compareFiniteWireFields` は全部の report/wire フィールドと順序付き辞書の全木を比較する。実 Keep の元フィールドは一致、RHS byte、write、辞書の子、raw addresses、step をそれぞれ一つだけ替えると不一致。次はこの補助と同じ Tape の原本読取りを一つの source checker に合成する。新しい固定段自体はまだ実装・証明済みと数えない。
- 未完: enum の子までの正の lane、旧 C456/C561 の動的 trace、G20/G21 の一般修理との統合、全体の C570 NFR、Rust、署名付き lane・一般 authored correlation。古い凍結命題と仕様は変更していない。

## Yulang2 との照合

work/dots-audit の X8/X9 は旧実機 exit 0 と `any -> {next: never}` を記録し、旧 where が未使用になったことも記録する。現行の正則主要解での K2 を実証する記録ではない。今回は I-114、現行 spec §10.21 の求解、§6 の観測同値と元位置保存に従った。旧実機の新たな実行や意味論の変更はしていない。

## 検証と公開

- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。焦点依存 4762 ソースの Git blob を照合し、新規 18 Lean ファイル（production 15、専用監査 3）を lean -j 1 --trust=0 -DwarningAsError=true で検証。manifest SHA-256 9ac2bc814567841e4ae95edcc704f13088fd46a1594ad356bcfb70bd8b1f0f80。40 件の公理照会は標準公理（propext、Classical.choice、Quot.sound）の範囲。新規公理、穴、native_decide、他 Audit の import は無し。
- 別の作業パスで、2 回の中間公開の各新規 Lean ファイルを GitHub から再取得し、blob ID と本文を照合、同じ strict 設定で再コンパイル。3 本の監査出力は初回とバイト単位一致。全部で exit 0。全体 lake build と tools/verify-lean.sh は指示どおり未実行。
- 13:30 UTC 枠。呼出を実際に受けた後の記録開始 2026-12-02T13:26:12.000Z、封緘 2026-12-02T14:16:23.394Z（50.19 分）。前回 C584 正常終了。正本 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9、終了時 ACTIVE。使用量枠は不明。
- 監査出力 SHA-256:
  - 1c86ccb2208b36c3f4423ff4c9358d4180173f6d2cace4bacede4459a5cc31cf : Cycle585I114RecursivePositiveWireFreeze.strict.log
  - 1450e9744b583fc4a5fc2956899f2d4f468e1a49f690563ee664504f957b988f : Cycle585I114RootRoute.strict.log
  - 9365cbc398fe0249103736271093ed31f491bcada8254f5ffec980fe6e53879c : Cycle585I114RootSource.strict.log
- 中間 commit: f6a374a0654dfe35b2f7c738e89b30fbf4fcd947、e9d88e9545e6586247ab72d6ac38b39c5fc1b78a。work/dots-main のみ 24 差分。既存 Lean は集約 import の追加のみ。integration・spec・Rust・lakefile は変更せず、質問ノートなし。
- 次の固定命題 blob: ea6353e499d1bb9af136c882f5c1d85eb896375b。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRoute585.lean 87902bcdc95076acbaece6b9db67e77a65f18ce5
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootSeatAlignment585.lean 23c0b67b335210894a72f9899f9b086cc442b0ce
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootSelection585.lean 0eed4b850146e5c0cdafdd7c08b91e28ae7cd3dd
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootRouteReplay585.lean c5aee92df03664d6f710ef0aa5adab6dcc8e8d3a
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootPhysicalReplay585.lean 064df820983e9b642f554a55a9e295949a7ff785
- lean/Audit/Cycle585I114RootRoute.lean 4108cc903b7a75409ae1de9d5363c00ac25d11ba
- notes/design/dots-cycle-585-solved-root-source-order.md a731080cabdfae65e13cb597b061a7675718c67a
- lean/Yulang.lean 46e8e2dac26c928c0f7df405a90871396d526ea5
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootCertificates585.lean cf8bcd0c679b6e74c1b8848427a276662d865e01
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootBody585.lean 10c0b262494a21f1f69eb9fcff3845f173840270
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootCompleteness585.lean e12f0373d6dd17b546bb731b24abfa11e837ac69
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootReachedInventory585.lean 67008ba705b430f3bfc527b905608c7441b57ee5
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootDomain585.lean 66ed28b410e3a126ca5768f3c3f259a294ff62e3
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootWireSupport585.lean 82bd84486f4cc94055f36bfa1748070dc9c91eea
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedRootWireRead585.lean 58d9ac3162f6b2aaa973cce1b49875e550267ae9
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePositiveWireGoal585.lean ea6353e499d1bb9af136c882f5c1d85eb896375b
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePositiveWirePremise585.lean 5f7f2c19afa35b40fd6ac5bd347713b5d1d6ee95
- lean/Yulang/GeneralDeclarativeI65I74SurfaceExactFiniteWireFields585.lean 2eefae3709b0fdb835f030c1bf84fb557c7f3812
- lean/Audit/Cycle585I114RootSource.lean 20f1d912cb4663e0fb8842ba2b164ab5c755fcef
- lean/Audit/Cycle585I114RecursivePositiveWireFreeze.lean 1e13ff8a9cb92a7208a151dc0df350cc8ef0cdd0
- notes/design/dots-cycle-585-recursive-positive-wire-boundary.md ea71edcdd5169728b787174073b57e0d4b05c4fc
