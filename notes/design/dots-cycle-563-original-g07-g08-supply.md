# I-109 段 4（固定周）：元の G07 選択・本体と G08 catalogue

状態: 目標定義を固定（2026-12-01 UTC）。新しい意味規則を決めない。
C556 §3 が名指しした既存の二つの命題をそのまま取り、
`OriginalG07G08SupplyGoal563` を **その連言**として固定する。
`SourceSupply522` を前提にして結論を取り出す目標にはしない。
次周以降も定義の本文と参照先の本文を変えない。

## G07

`SourceSupply507 → ∀ p s, ∃ source, ∀ exactSelected, ∃ anchor, ...`。
`p` は任意の元 `FullProblem`、`s` はその `SourceLedger502`。
一つの `SeparateChosenInputs517 p` を報告より先に選び、独立な
`ExactResidualReport508` の selected 枝ごとに、同じ元の有限
`OriginalSelectedWriteAnchor515` を示す。preorder に現れるすべての行を、
一つの完全な元 request と同じ物理座席で、選択欄と本体欄を別々に読む。
正確には `ReadsChosenPhysicalSlot517` が各行に `∃ i : Nat` を要求する。
この座席番号を宣言の raw ordinal と同一視しない。両欄が同じ request・同じ i を
使い、選択欄の本来の宣言位置は保持する。元アンカーの木は有限だが、固定命題は
全報告を通じた欄自体には有限性を要求しない。各報告には適合するアンカーを
一つ出せばよく、同じ報告から許される全アンカーの無関係な capture まで列挙する義務はない。
成功 report や computed output を source 欄に埋めて読み直さない。
C517 の往復・再構成は欄が与えられた後の定理。C521 に実 root/where の例はあるが、
任意の p と ledger で、報告をまたいで使える一つの欄を用意する点は残る。
postwrite 意味は同じ literal B6 の行を適用した後に限る。

## G08

`SourceSupply521 → ∀ p s, ∃ catalogue, (sound catalogue) ∧ ∀ exactReport, ...`。
`SourceSupply521` は `SourceSupply507 ∧ G07OriginalSplitSourceProducer517`。
C521 の同じ前提のもとで、各 p と s に一つの有限列を先に出す。すべての登録項目は
元の plain/承認済み nominal の個別チェックを通る。独立な原
`AuthoredBodyFrame393`、その実グループ、元の where の reader と
`ExactPlainRootWithOriginalWhere518` があれば、その列の項目だけから元 report 順の
wires と code を選び、同じ checker で読む。wires/code は報告ごとに選んでよいが、
catalogue は選び直さない。C521 の報告ごとの packet の存在や C522 の一実例だけでは
一つの有限 catalogue による全対象の被覆にならない。
次は実出現・endpoint を有限な候補にし、可変長の wire があっても各実項目を
代表で覆えることを、元の検査の側から分離して確かめる。

C562 は元 tape を保持する断片で元 ledger を生産したが、ここでは旧の量化どおり
任意の p と s。新しい C561 の stage を仮定に加えない。I-103 の抑止、
I-104 の書込み後の意味、I-108 の実端点と unused の扱いを変えない。
選出のやり直し、失敗からの別経路、G03b および G20/G21 に着手しない。
固定周なので証明も公理化もしない。
