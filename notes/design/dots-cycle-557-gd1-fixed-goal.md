# C557 / I-109: GD₁ の固定目標

対象は GD₁ だけ（C557 を固定の周とする）。今回の成果は新しい Prop の**定義**で、証明・公理化・検査器の実装は含まない。この定義と付随する範囲を後の周で弱めない。実証を C558・C559 に行い、C559 の報告でも閉じなければ、未達の部分を一つの名前つき命題に記録して、承認済みの次段に進む。

## 独立の有限断片

- 入力は実 `Current` と `authoredRegistry cur` の元の宣言オブジェクト。二つの検査器へ渡すのはその実 Current の有限な SourceBundle だけで、solver state・raw graph・適合モデルは渡さない。それぞれ元の順序の head と literal where を保つ。数値 ID が一致するだけの別宣言を取り違えない。
- head は非空。head とすべての実 where 引数に、変数と名前つき constructor application だけを許す。constructor は実 metadata 行と registry の解決結果が一致し、全 parameter kind が type。fallback のみの仮の handle、row/lower/upper parameter、元の record・variant・join はこの**正側の断片**の外。where の個数と app の深さに共通の上限は置かない。実 role 行が読め、関連型の出力欄、生成 binder、各 where の出力方程式がない。古い `StartShell` を丸ごと仮定して request や raw state の証拠を入口に混ぜない。
- 元の head と where の変数名の列を重複なしで明示。正の有限 wire は宣言の実 ordinal・その support・全 literal where の ordinal 列。Ready、Paterson の成立、各種 Scope・Signature の成立、意味を表す任意の命題、答えを入れた Bool は前提にも wire にも入れない。シグネチャと constructor arity の一致を「既に検査済み」として渡さない。
- **捕捉値の文法は狭めない。** `StableSmaller` は既存の全 Pattern capture の命題。書かれた syntax の文法と、あとから入る Pattern を区別する。正側断片の外にある失敗を、正の不通過だけから作らない。

## 固定された量化

```text
∃ positive : SourceBundle → Declaration → PositiveWire → Bool,
∃ bad      : SourceBundle → Declaration → BadCaptureWire → Bool,
∀ cur d, let src := cur.environment.source;
  (∀ w, positive src d w = true →
       NamedFiniteShellFragment cur d ∧ OriginalPositiveWire cur d w
       ∧ DeclarationReady (authoredRegistry cur) d)
  ∧ (NamedFiniteShellFragment cur d → DeclarationReady (authoredRegistry cur) d →
       ∃ w, positive src d w = true)
  ∧ (∀ w, (bad src d w = true ↔ OriginalBadCapture cur d w)
        ∧ (bad src d w = true → ¬ DeclarationReady (authoredRegistry cur) d)).
```

負の wire は元宣言／元 where の実 ordinal と、その head/where ペアに書かれた全変数の有限表を持つ。`OriginalBadCapture` はこの表を元の構文に代入した二つの実引数列について `Smaller` が壊れること。有限表は一般の Pattern を含めてよい。負の Bool はこの実反例のある wire を正確に照合する必要があり、恒等 false では達成できない。一方、すべての非 Ready 宣言についてその wire があるとは要求しない。例えば別の原因で失敗する未対応宣言を、この診断に食わせる仕様ではない。正の証明書の欠如・断片外は保留であって、言語としての拒否を宣言しない。

数学的な命題に Bool 関数が現れるだけで、計算可能な実装が存在したと報告しない。後続の閉鎖判定には、選択公理で答えを取り出す関数ではなく、独立な有限の元データ上で動く検査器の実体と、上の各節の証明を要する。[C462](../handoff/dots-cycle-462.md) の元 capture table と [C463](../handoff/dots-cycle-463.md) の準備表の外部健全性契約は既存。旧準備表の配線、G04Entry、元 SourceLedger、G07/G08、G03b には今周触れない。

I-108 の invariant 比較の端点分解と、I-109 が継承する実グラフ上の K2、unused の除外はそのまま。GD₁ でこれらの意味、またはモデル別の戻り道と共通の一本のどちらを採るかを決めない。
