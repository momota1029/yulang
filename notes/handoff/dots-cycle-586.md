# C586 | 元ソースから正の再帰 packet を作り、実 report/wire を全項目で照合

## 前回の固定命題をそのまま閉じた

- `unchanged_scoped_recursive_positive_wire_goal_holds` は `ScopedRecursivePositiveWireGoal585`（blob `ea6353e499d1bb9af136c882f5c1d85eb896375b`）のすべての連言を閉じた。任意の許容構文、実呼出し、一意の書かれた method signature、元再帰 operand のもとで、`makeRecursivePositiveWire` が返す packet は同じ File・occurrence・Tape の実 S2/S3 と正則主要型の実ルートに結びつく。呼出側は候補、辞書、本体、型変数の選択、適合モデル、event ledger を渡さない。
- soundness: 同じ元 ordinal を選んだ body・辞書が独立の `ExactSelectedReport` を満たし、source context、物理 receiver ordinal 0、全元 equation ordinal、宣言順の独立 root marks と `ReadsProblem` / `ReadsMarks` を満たす。この元 where-free 断片では子・書込み・追加 steps は無い。completeness: 独立の `SelectsDictionary` を満たす任意の辞書が、その元 File から実際に作られた同じ辞書の report と受理される wire を持つ。
- gate: 同じ File と occurrence から作り直した report/wire の全フィールドと一致する場合に限り真。子を含む順序付き辞書の全木、本体の所在と本文、全 raw 座標、mark と steps を落とさない。レコードの情報が一つでも違えば同じ source gate を通らない。この checker を、旧 C456/C561 や G20/G21 の一般 trace／出力認証の完成とは数えない。ファイルが異なっても全正規データが偶然同じ場合にファイル識別子の違いを検知する、という暗号的主張もしていない。

## 実ソースから適用・実行

- 元 `[loop 0].keep ()` の全前提で完成した同じ maker と checker を適用。実際に元本体 source 8、registry ordinal 3、値 `kept`、元 raw addresses `[0,1]`、receiver 0、子無しを得た。元 report/wire は受理し、本体の byte 開始、元 ordinal、書込みだけ、子だけ、辞書の子だけ、raw addresses、receiver ordinal、root mark、steps、呼出 index、呼出 File をそれぞれ変えた 11 ケースはすべて偽。これらは full maker を含む実 checker の `#eval`。Lean 定理は任意の異なる全 report/wire を別途扱う。
- 元再帰 `show_pack` は正則求解後の到達結果を正の packet に変えず、checker も真にしない。元 enum `seed::one` はこの再帰入口では走らない。元 enum 一般、または書かれた method signature が一意でない場合に、この実再帰 maker が正の packet を作らないことも証明。これは言語エラーにしない。一意でない元 methodや enum の scope を削らない。

## 次の固定段（実行 producer は未証明）

- `SurfaceEnumRootRosterGoal586` を固定。実 enum の元 File/呼出し/unique method/raw Tape を対象とし、更なる事前の typed input や child offer を受けない。一つの Tape router が元 enum を物理 ordinal 1、list を 0 で読み、元の root roster 全体、同じ二つの元キーをもつ各 literal where の型と byte、matching/mismatch を含む child roster の全順序を保存し、その全行から選んだ結果が独立な旧 `Selects` に必要十分であることを求める。
- seed の真の正例と seed head をもう一本書いた真の曖昧例が、それぞれ全 caller 前提を同時に満たして固定命題に適用した。前者は元親 ordinal 2 / source 6 / clause byte 269 の実子で `[0 matched,1 mismatch]`、独立な選出 2→0。後者は同じ元親で `[0 matched,1 mismatch,4 matched]` を保ち、正の選出なし。固定契約の型で確認したもので、新しい enum router の実行や実装済み判定ではない。
- 先に証明できる補助: 元 enum の唯一の owner と物理位置（where が無くても実読取り可能）、任意の元同一親で元 ordinal + source による実 typed where join、独立 child marks/roster と stage の全位置対応、元全候補の合成から旧選出への同値。次に同じ Tape からこれらを一度に生産する。enum の本体/wire、最終 C570 NFR、旧動的追跡、Rust、一般化や signed lane は未完。

## Yulang2 / 仕様との照合

X8/X9 の旧記録は exit 0 と `any -> {next: never}` を含む。現行の正則主要型が実 where に達する対照の再現ではない。今回は I-114 と spec §10.21、§6 の unused・元位置・観測同値を変えず、再帰では元片向き RHS に逆辺を足していない。enum は C582 の元実物理型を読み、旧 nominal metadata のモードを補わない。Yulang2 の新規実行や符号つき入口は利用していない。

## 検証と公開

- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。焦点依存 4772 ソースの Git blob を照合し、新規 13 Lean ファイル（production 10、専用監査 3）を lean -j 1 --trust=0 -DwarningAsError=true で検証。manifest SHA-256 4b5c365602c30d17d6fd8e6fec880f5b73bfa8df6f78a9968e4821206de1a85d。35 件の公理照会は標準公理（propext、Classical.choice、Quot.sound）の範囲。新規公理、穴、native_decide、他 Audit の import は無し。
- 別の作業パスで、2 回の中間公開の各新規 Lean ファイルを GitHub から再取得し、blob ID と本文を照合、同じ strict 設定で再コンパイル。3 本の監査出力は初回とバイト単位一致。全部で exit 0。全体 lake build と tools/verify-lean.sh は指示どおり未実行。
- 14:30 UTC 枠。呼出を実際に受けた後の記録開始 2026-12-02T14:31:31.114Z、封緘 2026-12-02T15:21:42.563Z（50.19 分）。前回 C585 正常終了。正本 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9、終了時 ACTIVE。使用量枠は不明。
- 監査出力 SHA-256:
  - f9bc024edc0ca207effb399fdf0866de09ac6eb084885838f3d5c04c958b9931 : Cycle586I114EnumRosterFreeze.strict.log
  - ad2ebafbe6afe5caf07045e9bb0675772894a742f1a9855d4113ef82dafbd73c : Cycle586I114RecursiveWire.strict.log
  - b71a3f0d5268c1365ca76a3e3bd45e44b2a194c46217f2da0b84c16cbe9bd911 : Cycle586I114RecursiveWireCore.strict.log
- 中間 commit: ce2acaf88f83b5bbbdbfe47c6a000abddbe29023、9381f575b9135f1eecb56cd049618ad42118fa08。work/dots-main のみ 19 差分。既存 Lean は集約 import の追加のみ。integration・spec・Rust・lakefile は変更せず、質問ノートなし。
- 次の固定命題 blob: 0daa69335c0a7c8a8f69f3fd83b7f502d4908762。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePositiveWire586.lean 5c2c5f28b33faca165e796e4c3e2c78f531be018
- lean/Audit/Cycle586I114RecursiveWireCore.lean 72bd3e193a1fbfcfbb0c2ca680942cbfc4e01b6a
- notes/design/dots-cycle-586-exact-recursive-wire.md 9be4b8fef3fce01c380f7b2a5999fa1c77cba0c9
- lean/Yulang.lean 52e497b3597479087f45334901b32a3641ff3be0
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePositiveWireActual586.lean e71a818125676de348d0c6923b0152f62933adf0
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveWireDomain586.lean 7eeb43be87d63686b41f16d86f3d83e1d59eb432
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRootRosterGoal586.lean 0daa69335c0a7c8a8f69f3fd83b7f502d4908762
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumRootRosterPremise586.lean 8d76471aaf580b703a39ef159fef908e4fc04c5f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumChildRosterFacts586.lean 6dc15ea5cb72e06ef84cb3a292b4e1c0f372ec64
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumSourceSingleton586.lean 8ff7485945cab7d285944cd2af3135a754595e64
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumChildAddressAlignment586.lean 8997a910eec5ae6a763c6093a16dbfcbe0f34483
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumElectionAlignment586.lean 9ea80cc9793b5cff1b8e3050ffa33ccc464b0033
- lean/Yulang/GeneralDeclarativeI65I74SurfaceEnumPhysicalSupply586.lean 4a2d1dd47db335f01a3479d1ab21d07fe686c0ec
- lean/Audit/Cycle586I114RecursiveWire.lean 08f8592b96c70940a34c5c174bd83c238ab116c7
- lean/Audit/Cycle586I114EnumRosterFreeze.lean b5a698d69c624d2ad6918b267864136fe520718f
- notes/design/dots-cycle-586-ordinary-enum-roster-next.md 62a37a9c935db80e85dab2fd78af558ad250f047
