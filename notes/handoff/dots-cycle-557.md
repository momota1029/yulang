# C557 / I-109: GD₁ の有限な目標を固定

この周に証明で閉じた段: **なし**。GD₁ の固定周（3周の1周目）。[設計範囲](../design/dots-cycle-557-gd1-fixed-goal.md)、[Lean の固定 Prop](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74GD1FixedGoal557.lean)。I-109 が承認した順序の最初だけを扱った。

## 固定したこと

- 実 Current に対する独立の `DeclarationReady (authoredRegistry cur) d` を既存のまま使用。検査器候補への入力は有限の SourceBundle と元宣言・元 wire のみ。head と literal where は解決済みの type parameter の named app と変数に限定、出力関連構文なし、範囲外の行は閉じたと数えない。capture 値そのものは既存の全 Pattern のまま。
- 正 wire は実宣言の ordinal、元変数の support、元順の全 where ordinal。結論は (i) 正の受理は元範囲・元 wire・Ready を保証、(ii) この有限断片の Ready なら正 cert が存在、(iii) 元 where とその support を読んだ有限 capture 反例の Bool は独立の `OriginalBadCapture` と同値で、受理時は Ready でない。負の完全性はこの反例データにだけかかり、あらゆる非 Ready の診断ではない。正側の不通過は拒否ではない。
- 新規の定理、証明、仮定、実装 verifier、仕様の意味選択なし。他段や G20/G21 の残箇所と I-108 で終了した中継研究は着手しない。I-108 の端点分解・実グラフ・unused の境界を維持、K2 のモデル別対共通経路は未決のまま。

## 検証

- 実開始 2026-12-01T09:27:11.485Z、封印操作 2026-12-01T10:17:18.332Z。最新 integration 0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-109 inbox 36b2494192f2ea370f261d712f02599f9d6f04dd、開始 work 9564eaf031d648ac9284b05185715458121f071c。C556 提案、C551 台帳、C462 の実 capture、C463 外部健全性契約、現行 roles spec を照合。Yulang2 の実機は未実行（目標の定義のみで実装・挙動の差分なし）。
- 固定 commit 52e815dcdc62b8eccf662ca79828d2900d433165、source 5adf620286a9d98cfa5062e7ccde235588300f61、専用 audit 314f27ce78ed4f0bc95ba00a6e3a00b4af0e8653、設計 2c5bda2b09d219a65a95e229ed65b8bd9a1327be。集約は import 1行の追記のみ。既存 production・spec は不変。
- Lean 4.35.0。起点の lean tree 両方一致。既存の import closure 3789 のソースを Git blob で一致確認して .olean を再利用。新規1ファイルの focused compile、専用4名の `--trust=0 -DwarningAsError=true` は各終了0。公開再取得の独立パスでも両方終了0。 全体 Lake、Rust、全体 gate は未実行。使用枠は不明。
- 心拍: 0 fd6d670b6df4d29f23e35539157350fcf9affe5a; 10 10 c6a479403eca6fde8b21f372b4d5d90d8c90b4df; 20 20 f9a2895a09b8d5aa889fc72072ecdebe803fb4f2; 30 30 ec69d1f51c2bd20222d29d8d7991cdf84a4c74fa; 40 40 09ddc733b840f21807933a75606e05b821993916; 50 9dcd769f3adcd82034b2f960268433ffe66a8040。

```text
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.GD1FixedGoal' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.NamedFiniteShellFragment' depends on axioms: [propext]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.OriginalPositiveWire' depends on axioms: [propext]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.OriginalBadCapture' depends on axioms: [propext, Quot.sound]
```

## 次

C558 からこの同じ Prop の証明と実際の有限 Bool 検査器に着手できる。C559 の報告までに閉じなければ、未達の点を一つの名前つき命題に記録して次段へ進む。固定した命題を取り替えず、見つからない正証明書を拒否としない。
