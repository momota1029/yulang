# Yulang dots cycle 502: 独立した元ソースの供給 SourceSupply

開始 2026-11-29 01:32:02.846343 UTC。Lean 4.35.0 と GitHub。モデル名・使用量の枠は不明。委譲なし。

## I-102 と統合先の取り込み

- authority `integration/m1-final` `a81ee5a8ed349d0de982208a47ad2527a94810ce` の
  常設 blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と I-102 blob
  `eb7e62b191e331414689fa9daa0502ef8e2e33a7` を固定取得。前回完了
  `1428e0d4b50297fda989839cdcb3fe6caf0dad87` とその完了心拍を確認。
- 共通祖先 `dc51fb0613f5df358f1ff4cc86a39dff22981a8b` 以降、authority 側で
  変わったパスは inbox 一つ。作業側の同ファイルは共通祖先と同一だった。
  両親を持つマージ `b5d1ef4ab3b93be07f37c46735924d2a0fc43012` を
  `work/dots-main` のみに作り、先端と ancestry、I-101/I-102 を読み戻した。
- I-102 が明示的に許可した C499 の局所仮説名二箇所だけを
  `admittedEndpoints` に変更した（`22980fdb529acc39fcfbe5b64f887630b4f171e0`）。
  旧 blob `c6c24a5222d47e9bca112926daf00f3fcbc1b0e7` → 新 blob
  `7642f9d812545b7c52119514e52dc7087d1a2e26`。監督の字句条件へ該当した
  禁止語だけの修正で、出力や定理は変更しない。他の旧Leanファイルは削除・改変なし。
  注文された再生条件は C500/C501 の隔離再検証に一致する。統合枝自体には書かない。

## 固定目標と既存の条件への接続

1. [`SourceSupply : Prop`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SourceSupplyGoal502.lean) を固定
   （blob `8395db4aae3d0153a121ea3c3874fc4389344055`）。任意の元 `FullProblem` で、
   同じ retained state の root または著者フレームを辿った where の実出現を対象とする。
   当該段階の独立 ledger について (1) 元の許可と出所、(2) 符号つき入力、候補、正の衝突の
   有限証明書と独立判断との両方向、(3) モデルの解釈を分けた。候補の意味、許可、
   既知の衝突は自由な「真」として受け取らず、元候補・有限出所・型の読取りから定義する。
2. [アダプタ](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SourceSupplyAdapters502.lean) で
   旧 G04 `basis.ExactFor`、G05 `G05ExactVisitInputs487`・`G05ExactLocalProtocol487`
   と全 `FitsFull` での意味、G06 `G06FrameInputExact498`・`G06SupportExact498`・
   `G06ConflictInputExact498` を該当部から導いた。G05 の visit は元の候補位置、許可済み
   prefix、root guard と座標開始を別入力として保つ。G06 の正の衝突は
   **元の全 `Fits`** で候補 head が不可能な条件を明示。G04 の既存符号つき入力は
   `the_existing_scoped_G04_replay_fills_the_signed_supply_both_ways502` で、C480 の論理上の有限再生
   から独立条件の両方向を得た。これは古典的選択に基づく既存入力からの再生で、実 compiler が入力を生成する証明ではない。
3. [モデル範囲](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SourceSupplyModelRange502.lean)。
   独立に古い全モデルで意味上の衝突を証明すれば G05 と G06 の両方へ供給できる。
   逆に任意のモデル述語を `FitsFull` から `Fits` に戻せることは、**同じ**各旧モデルが
   保存等式まで満たすことと同値。`FitsFull` だけの結果を G06 の旧モデル証明に用いない。

## 具体化が空でないこと

- [実スカラー元フレーム](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyNonempty.lean) は
  元 role 7 の record field 20、実 root 0、実 field 1、where が使う tail binder 8。
  元の frame decoder が許可された実 where site を返し、実 old/full fitting model がある。
  期待 int に対し実 string 行。owner 77 が未完なら構造上の候補でも正の衝突ではなく、
  完了した時だけ元のキーが既知になる。不正座標・不正トークンは拒否。
- [G05 の全局所意味と有限読取り](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyScalarProtocol.lean) は
  同じ元候補で、完了前は unresolved、完了後は definitive mismatch のみ。
  識別子や入力が読めないことを自動で unresolved にせず、独立した裏づけ不足を使った。
  [別の本物の mixed record/native 入力](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyMixedMatch.lean) では
  G05 rigid match の枝にも実 head の導出があり、任意の retained fit で意味を得る。
- [G06 の三入力全部](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyExactScalarClash.lean) と
  [段階全体の具体化](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyScalarRealization.lean)：
  元スカラーの独立衝突キーを全て特徴づけ、実有限 decoder の両方向から元の G06 dispatcher に接続。
  同じ ledger で許可、証明書、モデル条件がそろう。任意の元問題について供給を得たのではない。
- [有限経路](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyFiniteProbe.lean) は任意の固定元行リストで
  独立な rigid path と行番号・構文移動の有限パケットを両方向で照合。元の行番号と field label
  の誤りを拒否。経路は所在を示すだけで、根拠の無い output 行を利用可能にしない。
  独立の join 分岐や未検査の residual を rigid な移動とは扱わない。
  [二経路の衝突 decoder](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle502I74SourceSupplyClashDecoder.lean) ではさらに、
  任意の固定問題と独立 ledger で、元候補と引数、二経路、支持 alias、型タグを確認した
  有限証明書が存在することと独立な `KnownClash502` が同値。実例では owner 未完了、
  違う raw 行・site・期待タグを拒否する。旧モデル反証の供給は別条件のまま。

## 未達と次

- I-102 の名前つき目標、既存前提への条件つき接続、単一の実非空段階の具体化は達成。
  **すべての実段階での `SourceSupply` は未証明**。現在の signed 再生は入力を受けた後の結果。
  次は、実 frontend からの原票の保持、自明でない一般の候補ローカル証明書、
  arbitrary な実候補に対する old/full の衝突意味の供給をそれぞれ切り分けて進める。
  現在の raw rigid probe がすべての型不一致を決めるとは主張しない。G07 は未着手。
- G04Entry、G05Goal、G06Goal、仕様・verifier は無変更。§6.3 の出所と raw K2 の区別を再確認し、
  旧 Yulang2 の X4 は監査では record 注釈構文までの失敗であって現方針の根拠にしない。旧実機は未実行。
  新しい仕様判断は行っていない。質問ノートなし。

## 公開対象の検証

- 中間 A `4be3a4b40fdf1373b4c52ef73066b3804c17896b`、B `076e1fbc67255c7d2615168f11588938c08d610e`、C `6ac0e50cf7a9636294b0e61c3b6440c5b8ae474a`。固定 commit の追加ソースを読み戻し、厳格な Lean 4.35.0 `--trust=0 -DwarningAsError=true` で対象を再検査。新規 production 11 本、独立 Audit 11 本、44 の公理確認は標準三公理のみ。小さな全新規モジュール集約と focused Lake 12 jobs が通った。Audit 同士の import は無し。
- exact 検証ログ SHA-256: A `1c1e3bc701b6e42d25db04d943fed65279c1ec1e827c4464e4daf6509f820281`、A+B `3becb4bcdac0eab7ca754881caa3e66881c44c823807eb81652fef40d50382cb`、A+B+C `9df2d37966413abe5edf23e8ec0d1983cb05086b0f695ad1065f47fc382b8bd4`、focus `c39d2d308d3ef4a47e64e9104ebcb34c01bd0ca7207a8f0680418171f1f833f7`。全体 Lake、監督用 verifier、CI は実行していない。
- 固定差分30パス。25件の新規成果、本報告、umbrella 追記、I-101/102 の merge、許可済み仮説名二行、心拍。作業枝以外は不変。開始から約50分。
