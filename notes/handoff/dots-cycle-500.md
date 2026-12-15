# Yulang dots cycle 500: 固定 G06Goal の証明

道具: モデル名は不明、Lean 4.35.0 と GitHub; 委譲: なし

## 固定条件と結果

2026-11-28 23:31:31.461 UTC 開始。authority `integration/m1-final`
`46cf6f91fd34dce95eb28aa4c81a4e8939bd24b9`、常設 blob
`7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-101 blob
`b9fd02137350cb0d144866f08b5c2a40557250f4` を再取得。前回成果
`c5a347f9907c034e9d1fac370773ae753ce48039` と完了心拍を読み、同時 writer
なしで `work/dots-main` を継続した。G05 と同様に、目標の宣言には手を加えず、
必要な補題を別定理に組み立てた。

[`fixed_g06_goal_holds_with_the_original_concrete_dispatcher500 : G06Goal`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06FixedGoal500.lean)
は任意の `FullProblem` に前回の実入口を一つ選ぶ。旧 Flat481 の振る舞いを
全て保ち、二方向の混線を拒否。新レーンの raw 根 K2 の同値・優先は物理表や
独立 reader の仮定なし。残りには固定命題の独立な元フレーム許可、正の型付き
不一致、根拠付き行・完了入力をそのまま受け取る。有限 witness が通れば元局所意味と
**任意の同じ状態の適合モデル**での元 where の証拠が得られ、元局所意味があるなら有限 witness が存在する。
追加 callback、排他的なモード制限、前提の弱化なし。固定命題 blob
`93e30f2a6bdfdc6966e52e47a616bab755e92e7a` は保持した。

## 検証した実例と補助定理

- [mixed frame 回帰](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle500I74G06MixedFrame.lean)では、role 7 の開いた
  record と宣言済みの行共変・値不変 head を同じ元フレームに置き、role 8 の
  第二 where 引数を実際に読む。別々の authored 上下端と全 issuer を保った同じ
  packet は、owner 77 の前後でそれぞれ遅延と準備完了だけを受理。誤 issuer、
  欠けた cross atom、欠けた native binding atom を拒否する。それぞれ同じ
  報告 key と where の読みを保ち、不合格箇所は出典・比較・束縛に切り分けた。
  [実適合モデル](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle500I74G06MixedFrameFit.lean)で元 where 証拠も確認した。
- [正の型付き不一致](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle500I74G06TypedConflict.lean)では、実 string 行と
  literal int の要求の不一致を、元候補・実 center・正しい型タグ・行の根拠・
  すべての適合モデルでの head 不可能性から独立に構成。正しい完了後だけ受理し、
  違う型タグ・位置・トークンを拒否。元フレーム reader の成功は必要ない。
- [独立入力の再符号化](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06SourceViewInvariance500.lean):
  同じ元状態・根拠付き行・許可・衝突意味なら、異なる正確な reader/表でも
  有限 witness が存在する報告は同じ。reader 自体が同じなら、同じ packet の
  採否も表の表示に依存しない。
- [raw graph の読取り範囲](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06RawFootprint500.lean):
  元の式行と有向 bound 生成辺が同じなら raw K2 と同じ表での constructor 既知検査は同じ。
  上の回帰の native 変更はその両者を変えない。
- [受理したトークンと同じモデル](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06FixedReceiptModel500.lean):
  ready/delayed の受理に使った元フレームを一つ読み戻し、任意の適合モデルでその
  同じフレームの全 head と where の意味を得る。後から同じ key の別サイトを選ばない。

## 統合前の注意点

[C499 字句条件の再現と二行の修正案](../design/dots-cycle-500-c499-identifier-integration-note.md)。
前回の公開ソースに残った局所変数名が監督役の字句 gate に触れる。別コピーで
二箇所だけ改名し、厳格コンパイルと同じ公理出力を確認した。原本は追記制限を
尊重して触っていない。統合役の指示がないまま修正適用や verifier 改変はしない。
さらに同じ改名案だけを入れた隔離コピーで、推移的に依存する対象 production 10 本と
独立 Audit 13 本を厳格再検証し、全て終了0。公開中の C499 には何も適用していない。
この限定再検証のログ SHA-256 は `ab649fe19ccf0bc836439e09afb82eb00d564278f428d1efa8612e0b56d95cc4`。
また作業枝と authority の共通祖先は `dc51fb0613f5df358f1ff4cc86a39dff22981a8b`。
最新 authority の inbox-only コミットを作業側の権威ファイルへ上書きせず、
独立した固定参照として扱った。監督側の統合検査を通ったとは記さない。

## 範囲と残り

- 削除なし。G04Entry/G05/G07、旧入口、spec、固定 G06Goal と verifier は変更なし。
- G06 は**固定命題の独立前提つき**。許可や完了情報の producer、候補の選出、
  辞書と子の実際の発行は含めない。準備完了は元の選択引数の下端であり、
  兄弟の更新の安定性やファイル終端の最終分類ではない。
- 既存 spec §6.3 の根拠付き展開・raw 根 K2 の区別を再確認した。I-93 全体、
  旧 Yulang2 実機の新しい照合や全言語の実行は未実施。
- 次は監督側で既存字句問題と受け入れ gate を確認し、残りの発行・選出の境界は指示を待つ。
- 当初の大きな実例の局所 Lean 検査はメモリ上限で中断し、環境を再接続した。
  実出典の区別は保ったまま native の literal／union 端点で分け、対象監査を短く再実行した。
  使用量の枠は不明。

## 公開・検証

- 中間 A `404a8433286c5f278386392bc51c52991050008e`、B `14da06b42defef72be30a84f842d08b854b3ef06`、C `d52e39b6ec0fd32eaf93aa463e1e47b95a0a998d`。各コミットから検証対象の正確なソースを取得し、手元・Git blob と同じ内容を再構築した。新規 production 5 ファイル、独立 Audit 7 ファイルを Lean 4.35.0 `--trust=0 -DwarningAsError=true` で対象再検査。20 宣言の公理は標準の `propext`、`Classical.choice`、`Quot.sound` のみ。新規モジュールだけの集約 import と focused Lake 8 jobs を確認。Audit 間 import はなし。
- ハッシュ (SHA-256): A `2cc6d9d0c29ed21f6bc82f9e94fbd67fd0c74dcdf1caa7477c72a4af60353ca9`、A+B `045455b7fa27e54ea425c07cf5210ee8b335b9e68bd20b09c370d5f2302b0d35`、A+B+C `bb6daba5ccaa63b458925996847dc542e7f271703dd715213bd411907fb89464`、公開対象 focused Lake と小さな集約 `7191c1aa5004f38912f01e9c9ffb70379e956258183564fc1c3cc3b14c12a4a2`。全体 Lake、監督役 verifier、CI は実行していない。
- 19 新規成果ファイル、既存 umbrella の import 追加5行と心拍のみ。本報告を含む固定差分22パス。削除なし。開始から約50分。
