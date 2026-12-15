# Yulang dots cycle 501: 同じ元フレームの保留がいつ解けるか

道具: Lean 4.35.0 と GitHub。モデル名・使用量の枠は不明。委譲なし。

## 固定した入力

2026-11-29 00:32:12.191309 UTC に開始。authority `integration/m1-final`
`46cf6f91fd34dce95eb28aa4c81a4e8939bd24b9` の常設指示
`7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と I-101
`b9fd02137350cb0d144866f08b5c2a40557250f4` を再取得。前回の公開
`7bb00161d2cb820ddd4a30399159f1c942bcdbf3` と完了心拍を確認。
共通祖先 `dc51fb0613f5df358f1ff4cc86a39dff22981a8b` 以降の authority 側
inbox-only コミットは独立の固定指示として扱った。既存ソースは手を入れず、
C500 の固定 `G06Goal` とその証明はそのまま。I-101 の先行 Audit 取り外しは
C498 の 16 辺の明細を確認。今回の Audit 同士の import と削除はなし。

## 検証した定理と用途

- **G06 局所分類の健全性・完全性。** [サイトキーと実デコーダ](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06SiteKeyAvailability501.lean)。
  同じサイトキーなら、別の問題添字のサイト同士でもキーに選ばれた where 引数の
  下端・中心・上端の三つの名前は等しい（フレーム同一や同じ意味とは言わない）。
  同じ固定問題と exact な独立入力で、同一キーを ready と delayed とする別々の
  witness が両方通ることはない。raw 根 K2 がなく、元サイトの許可と head/where 相関が
  あるとき、どちらかには通る witness がある。固定 G06 の支えであり選出ではない。
- **支持の単調性と同じトークン。** [パケットと支持](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06PacketSupport501.lean)。
  同一 ordinary 状態で provenance を固定し、完了元を増やすなら裏づけ行は増える。
  同一問題・同一フレーム reader と exact な新旧支持表では、同じパケットの ready は
  前から後へ、delayed は後から前へ保たれる。相関まで実際に読めた元フレームに限り、
  パケットは該当下端に裏づけのある constructor があれば ready、なければ delayed。
  未読や相関失敗をそのまま保留とは扱わない。正の不一致 reader は後者へ流入しない。
- **どの完了元を使ったかの健全性・完全性。** [有限経路](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06FiniteOwnerRoute501.lean)
  と[同じパケットの変化](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06LiteralOwnerTransition501.lean)。
  元の alias 証明のうち相互 ordinary bounds は新たな完了を要求せず、支持つき
  方程式の正逆リンクと constructor 行にはそれぞれ独立に宣言された出典が必要。
  任意の provenance・下端・型タグについて、元の `Knows` は、必要元がすべて完了した
  有限経路があることと同値。provenance・問題・reader が同じ条件で同じトークンが
  delayed から ready に変わったなら、後で完了した経路内に、以前未完の元が
  少なくとも一つある。経路は一意・最小とは主張しない。
- **有限段（補助）。** [個別](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06FiniteStage501.lean)・
  [固定問題の一様版](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06UniformStage501.lean)。
  固定した ordinary 入力・provenance の下で、完了元の単調な列とその合併にそれぞれ
  exact な支持表があるとする。合併で通る同じ ready パケットはある有限段以降ずっと通る。
  元フレームまで読めた断片で合併の delayed は全有限段の delayed と同値。
  さらに読み取り関数も固定すれば、一つの有限段以降は、旧レーンを含む envelope の
  全パケットの値が合併時と点ごとに一致する。有限な ordinary 行の各支持がある有限段で
  つくことによるもので、sibling 更新や実行時の停止性の主張ではない。
- **変化回数の上界（補助）。** [支持行の長さ](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06ChangeBudget501.lean)。
  同一 ordinary 入力で裏づけ行が増えると、そのリストは元のリストの部分列として伸びる。
  reader を固定すれば、どれかの実パケットの採否が変わった段では支持行数が厳密に増える。
  任意の有限区間 `0..n-1` における観測変化の回数と最初の支持行数の和は、
  n 段の支持行数以下。初期 ordinary 行数が上限という主張で、変化の時刻や
  スケジューラのステップ数を上から抑えるものではない。

## 実例と制約

- [二所有者の監査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle501I74G06PairedOwnerMatrix.lean)と
  [経路の監査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle501I74G06PairedOwnerRoute.lean)。
  前回の実 record / native 混合フレームとパケットに対し、すでに ordinary 状態にある
  alias を出典 77、別の constructor 行を 88 として独立の支持を設定した。
  どちらかだけでは保留、両方のときだけ ready。全ての release リストで、
  77・88 の所属だけが結果を決める（順序・重複・他の ID は無関係）。
  具体経路は `[88,77]` で、任意の後段完了経路にも両方必要。
  これらは独立に供給された完了の試験で、完了が発行されることの実装ではない。
- [再符号化の監査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle501I74G06LiteralReencoding.lean)。
  元サイトとパケット内ローカルデータが同じなら、原票の符号だけを変えられる。
  同じ許可範囲を持つ新 reader でも、古いトークンをそのまま渡すと ready も delayed も
  拒否される実例を確認した。
- [normal の境界監査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle501I74G06NormalBoundBoundary.lean)。
  同じ未完了 alias 行と著者の int 行でも、相互 normal bound が既にある場合だけ、
  完了元が空の別経路により読める。投影は Equation を絞り normal 自体は変えない。
  これは既存の入力モデルの境界の例で、実 compiler の誤りを観測したものではない。
  将来の source-to-checker 接続では `OpenBound384` のように、normal に置く等価関係の
  出典を物理的な存在と区別して確かめる。今回の定理からは自動で得られない。
- §6.3 の 157・168・182・197・213 行と設計 G06 を再照合。旧 Yulang2 の X4 は監査
  oracle で record 注釈構文までの失敗しか観測せず、現仕様の重みにはしていない。
  このサイクルでは旧実機未実行。G04Entry、G05、G07、旧入口、仕様、既存 Goal、
  CI、既存 verifier を変更していない。実際の候補選出・辞書・子の発行も未検証。
- C499 の局所変数名の字句 gate は前回の検証済み修正案のまま。対象 C499 ファイルは
  変更せず、C500/C501 を統合済みとは書かない。次の候補は、監督役の字句対応を確認し、
  選出・発行の境界は新しい指示を待つ。新たな意味論の転換はないので質問ノートなし。
  追加で、同じ二行の改名だけを入れた C500 の隔離再ビルド上に、今回の
  9 production / 10 Audit を厳格再実行し全て終了0。未改名側の10監査出力と
  バイト単位で一致した（要約ログ SHA-256
  `16cd5f0d6f3c459801e5199efb9bae2e519ec4dcb221f5936d3712ef6a7592e6`）。
  監督役 verifier の固定字句・要レビュー正規表現を今回の19 Lean 追加ファイルにだけ
  当て、いずれも該当なし。監督役 verifier 全体を実行したわけではない。

## 公開・検証

- 中間 A `21b3f117308d6ae1a6a7fc097bb8bfdede40d99e`、B `d3c2f150cae5d2dcd64641aaf2b946dd128d6f69`、C `087d77f065e24545accb89c1ffb999db4eb41f59`。各コミットから検証対象の正確なソースを取得し、手元・Git blob と同じ内容を再構築した。新規 production 9 ファイル、独立 Audit 10 ファイルを Lean 4.35.0 `--trust=0 -DwarningAsError=true` で対象再検査。38 宣言の公理は標準の `propext`、`Classical.choice`、`Quot.sound` のみ。新規モジュールだけの集約 import と focused Lake 11 jobs を確認。Audit 間 import はなし。
- ハッシュ (SHA-256): A `e92a95d1c81fecc35db90cc16e6d35dd1c3a7e74612bd04030a60edb822348d6`、A+B `414b2fe2cd1eb9a50c1026ac4cb6b6937f91092a4b58a74bc1d9ecbf997c0bf4`、A+B+C `59a36e521ad22f5e24174fbc768035cb77771a17102cad2a6ea49a2c9cc772b6`、公開対象 focused Lake と小さな集約 `6a60cde7f3c6745ec34fb75edb37316c5326d966d93afdcd8916876ae3eed035`。全体 Lake、監督役 verifier、CI は実行していない。
- 25 新規成果ファイル、既存 umbrella の import 追加9行と心拍のみ。本報告を含む固定差分28パス。削除なし。開始から約50分。
