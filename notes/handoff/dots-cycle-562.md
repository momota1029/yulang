# cycle 562: 固定した元 SourceLedger 生産命題を証明

I-109 段 3、2 / 3。**`fixed_original_source_ledger_producer_holds562 : OriginalSourceLedgerProducerGoal561`** を証明した。凍結 C561 blob `20eedcbd49633ff7711de58a4f6cb7794bebb742` の本文を変更していない。

## 一つの元 ledger と実イベント

- 任意の元 `FullProblem` と同じ問題の実 root / where 要求、高々有限の元イベント tape を受け、同じ focused 問題で一つの `originalStageLedger562` を組み立てる。Table の元行、著者順、元の出力座席と旧 owner、先行 issuer の完了印、C498 の同じ元 where 位置を記録順で保つ。何もなければ別名や完了を補わない。入力は既存 ledger、prior、typed signed 診断、完成した消費側 report ではない。
- authored の元イベントは二つの ordinal の並びと、そこで選ばれた最初の raw 行をそのまま replay。元の `Read` はその権限を含む著者列に移しても、元の式・選択・uses が同じである。released は同じ元 output の旧 owner・raw ordinal・行・実 native write・origin ordinal と現行相の grant を保持する。一つの ledger から両方の必要な prior を得る。
- `original_stage_backed_row_iff_actual_authored_or_completed_origin562`：任意の元 raw 行の利用可否は、元著者出所か、同じ元 issuer の実完了印を持つ出力出所の存在と同値。旧 owner の番号が同じなら、同じ stage の owner 整合性から元 request・role・宣言も照合する。保留の出力は raw 行から消さず、同じ値に独立の著者出所があればそれは使える。
- この ledger に既存 `SourceAuthority507`・`SourceCertificates507`・`SourceModelSound507` を C507 定理から与える。肯定的 G06 ordinary 衝突が出たなら、同じ元候補で全 capture にわたり native 読みがない。I-103 の抑止は保留・拒否・選択の付加規則ではない。
- 既存の signed 入力が元 authored の head・宣言・raw・uses・出所、または同じ released の元行・write・現行 phase に一致する場合、二つの bridge が対応する `PriorPhase.ExactFor` を返す。別の typed geometry の生産や完成 report の推定ではない。

## 有限の実行版と境界対照

`readOriginalStageRelease562` は元 native 位置、同じ issuer の耐久した完了印、同じ phase の現行 grant の三件を実データで検査する。任意の stage/output と指定された phase/write/ordinal について、`stage_release_is_some_iff_original_placement_completion_and_current_grant562` は受理と独立な三条件を両方向に示す。戻った event の全座標と phase は指定どおりで、既に独立に成立している event は元の同じ指定から再取得できる。検査対象の stage tape が front end の全入力で得られるとは言わない。

1. C503 の物理 string 行を元著者として組み立てた ledger でも、旧 ordinary 衝突の根拠と実 native 照合が同居する。同じ occurrence では任意の token に対し新 positive mismatch が出ない。
2. 同一値の二つの raw 行を実際に持つ元問題で、独立に型が付いた著者 read の順序 `[(1,0),(0,1)]` と選ばれた raw 1 を保持。単に等しい値から決める既存 decoder では `[(0,0),(1,1)]` も読めるが、この順序は当該 event の prior とは一致しない。
3. 一つの実出力座席がある原票で、未完了の ordinary/native 配置を raw と produced に保ったまま、独立由来がない間は backed にしない。独立の著者出所がある場合は同じ値を使える。実 native board と grant を別に与えても、同じ元 issuer の独立完了印がなければ有限 reader は none。一般の正方向は上の iff。新しい実機コンパイラ走行や一例で全言語の可到達性を主張しない。

## 公開と検証

- `work/dots-main` のみ非 force、主証明と初回監査 `ee2e06fe7ebed9803b5a925d02b77b7828920ddc`、有限 release reader と第二監査 `9f57544ee56675c0f3c2586c4520e3a2871b264a`。既存 Lean 本文・仕様・計画は不変更。新規 production 4、専用 Audit 2、集約 import 4 と公理照会 5 行だけを追記。報告と心拍は別管理。
- 公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)。対象の必要閉包の 4,730 Git source bytes と依存名を照合（既存同一 4,556、個別再コンパイル 174、全終了 0）。閉包 SHA-256 `8e7fca3e7d788521741f277ce8c36be3112c16a9a6d808e9d37512836765f561`。
- `lean -j 1 --trust=0 -DwarningAsError=true` で新規4本と監査2本、公開した固定バイトを取得し直して別パスで全6件に再実行、いずれも exit 0。16件の公理照会は標準の `propext, Classical.choice, Quot.sound` のみ。再取得監査ログ SHA-256 `93b793a575088941b2178a453ad6e6d672fa38a2339afef5eeb5baa1f9814d4e`・`d3c4604c5acfd0db8db9b451e38467e834d4d883651f655caabeed4d24ea2422`。全体 Lake、監督用 gate、CI、Rust と Yulang2 の実機は未実行、使用枠は不明。
- 実開始 `2026-12-01T14:30:58.500Z`。権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714` の常設 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と inbox `36b2494192f2ea370f261d712f02599f9d6f04dd` を読み直した。C561 正常終了 `e80acecb2c19c6eb5f6a4d2fa8f244133e8fe460` から開始、全面 STOP なし。開始心拍 `ec35d2d18b38e418157603ccf2dda40f7822dab7`、約10分 `17117db9b3217e4cf2f7bc86d0dbb4ea15dca7b6`、今回の終端心拍は約 20 分。固定目標、両 handoff、実際の境界対照と完全な公開再検証まで終え、同周に次段を始めない。

## 次

固定 Stage 3 は閉じた。**元 tape を保持するこの断片**での証明であり、旧状態だけから全 tape、未記録の完了、あるいは G04 signed の全情報を得るとは言わない。G07/G08 の供給命題、G03b、端点 graph や modelwise/common の量化は変更していない。次周は最新 inbox を読み直し、変更がなければ I-109 の次段 G07/G08 の目標を先に固定する。質問ノートなし。
