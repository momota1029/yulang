# I-142 / C677 固定前の設計

- 解決済みの式は C675 の Resolved をそのまま使う。request と catch の番号は別々の操作宣言表位置。操作宣言の key 列は重複しないという整形式条件を、infer の入口でも検査する。異なる位置で key を共有させない。追加 effect heads の重複を禁じるものではない。
- 外部の単相計算束縛は閉じた値型構文と即時行の解決済み effect key 列の組。例 action : int ! [io]。列は有限な注釈であり、実返却に残る行のモデルには有限台を仮定しない。局所 let の計算と値束縛の規則は変えない。
- Declared の判定は既存の独立な CommonEffectRecursiveSource.Typing に直接接続。request の表 lookup は §10.3.1・§10.5.2、handler の lookup と permission.allows 前提は §10.11、protect/release の入力境界と permission は §5.4–5.5・§10.3.2–4。境界や handler の注釈に由来する解決済み Fin scope と許可集合が規則の入力であり、coreView で forget した入力や solver の出力ではない。出典となる注釈から、この AST へ落とす elaborator 自体は信頼境界。
- 外部束縛の宣言的解釈は閉値型と、列の head の和集合。制約生成側では値型の上方関係と effect 行の包含を別々に作る。C675 と同じ有限 solver、0 個の全称の除去、正規化と準備の二入口を使うが、外部行対応に合わせて別の infer を凍結する。
- 新しい Prop はスコープ数、任意の宣言表・外部環境・AST、その表の種の整合性と key 一意性、実際の infer の返却要素、任意の自由行と型パラメータを量化する。宣言的型付けが結論。名前解決器の正しさ、完全性、主型性、停止性は含まない。
- 既知の echo の多相 arm は監査が宣言的導出を載せたが、実 infer は deferred。今回は境界の記録のみ。I-143 はまだ発効しない。

## 固定した規則と注釈の対応

| 独立な判断の入口 | 仕様・ここで使う入力 |
|---|---|
| var / BindingTyping.mono | §10.5.1。外部の束縛位置、閉じた値型、明示された解決済み即時 effect の和。 |
| lit / lam / app | §10.2・§10.5.1。基本型と空行、仮引数の computation、適用先の出力行と関数側の即時行。 |
| letValue / letComputed | §10.5.1。構文値かつ純粋な経路と、右辺の即時行を本体へ合流する単相経路は独立。 |
| branch / pair / fst / snd | §10.5.1。分岐と両成分の行、投影で保存する即時行。 |
| emptyRecord / record / field / variant | §10.2・§10.5.1。部分型付けを残し、値・rest や payload の実行行を残す。 |
| request | §10.3.1・§10.5.2。解決済み操作位置の lookup。effect key は family・operation・family 型引数の同一性のこの断片でのコード。operation-local 多相変数は key の成分でない。異なる宣言位置の key は異なる。 |
| handler | §5.4–5.5・§10.5.2・§10.11。外部 computation の反変の可視性注釈が与える incoming permission が、対象宣言 key を許すことを明示。.all は glob、.only は解決済み列挙。継続は元の action 行、arm は residual の後で合流。 |
| boundary (.protect scope permission) | §5.4–5.5・§10.3.2–4。呼出側と内側を隔てる実際の境界を Fin scope として保持し、境界契約で決まる許可を mask として保持。scope を型の出力から求めない。即時行だけを変換。 |
| boundary (.release scope permission) | §5.5・§10.3.2–4。同じ境界識別子で、対応する反変注釈で許された露出を即時行に適用。潜在 callback の型を暗黙に書き換えない。 |

宣言表と注釈は elaborator を信頼する解決済み入力。個々の注釈が本当に記載された source の位置や、どの family が列挙から key に解決するかをここで検証したわけではない。C675 の coreView が許可を忘れる箇所は、宣言判断・生成・infer が実際に使う body.embed の代わりにしていない。既存の多腕・partial handling の規則を今回の AST に加えない。
