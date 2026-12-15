# I-110: 小さな表面断片から NoFalseRejection (A) まで

**提案のみ。** 推奨は **案1: 出力なしの一段 `where` と、実際に到達する K2**。次に着手する断片はこの提案を読んだ上で決める。今周は Lean の証明・lowering・目標 Prop の固定をしない。[C443 の A/B の区別](dots-cycle-443-no-false-rejection-design.md)と [I-109 受入照合](dots-cycle-567-i109-acceptance-map.md)を引き継ぐ。

## 案1（推奨）: 一段の literal where、異なる元候補、到達点での K2

現行仕様 [§2.1–2.2](../../spec/02-declarations.md) の束縛と単一ファイル可視性、[§3.1–3.3](../../spec/03-expressions.md) の literal・名前・適用、[§4.3・4.5・4.7b](../../spec/04-types.md) の閉じた record・nullary enum・型順序、[§6.1–6.4・§6.5 の value 引数の不変性と K2](../../spec/06-roles.md)、[§10.8.2・§10.14](../../spec/10-inference-core.md) の直接再帰と呼出し側候補。章6末 K2 の例を、元構文と位置のある一つの小断片にする。

- 章6の規則に従う固定 prelude の型・宣言を出発点に（同じ名前の field/companion/effect method を足さず、§6.4 の既存の優先順を適用）、単一ファイル内の、互いに異なる nullary enum、単項 role の receiver signature 一つ、明示した単純な method 本体、named head の impl、リスト型 head の plain binder とその **literal where 一つ**。leaf の head は有限の rigid 名に限るが、同じ head を持つ別々の可視 impl も構文領域に残す。各入力の可視候補はファイルに書かれたもの全部で、合格した候補だけを残さない。構文上は関連型スロット **0**（method の戻り型は関連型ではない）。
- 呼出し側は既知の nullary 値、単要素 list literal、または注釈付き引数を一つ取る直接再帰から来る一種類の構造型まで。直接再帰は「本体が一フィールド record、当該フィールドが同じ binding の再帰呼出し」の形に限る。閉じた構造型の実再帰辺はその式から出し、入力 AST に型循環・既知 head・winner を持たせない。
- 除外: import・辞書の持ち越し・cast・effect/row・default・関連型・糖衣・複数 where の安定化・native grant・任意の制約由来の再帰。型の分からない一般の式や診断網羅は対象外。対象外は lowering の範囲外であって言語エラーではない。

表面テストの候補（まだ実行していない）。共通の宣言:

~~~~yulang
enum seed = one
enum stone = pebble

role ShowAtom 'a:
    our x.show_atom: () -> str
impl ShowAtom seed:
    our x.show_atom u = "seed"
impl ShowAtom stone:
    our x.show_atom u = "stone"

role ShowPack 'a:
    our x.show_pack: () -> str
impl ShowPack (list 'a):
    where 'a: ShowAtom
    our xs.show_pack u = "pack"

role Keep 'a:
    our x.keep: () -> str
impl Keep (list 'a):
    our xs.keep u = "kept"

my loop(n: int) = {next: loop n}
~~~~

末尾の調査対象は**別々の入力ファイル**として足し、診断例で成功例のファイル全体を壊さない。

| 末尾の元呼出し | 予想する独立規則の結果と受入試験 |
| --- | --- |
| `my result = [seed::one].show_pack ()` | 親は `ShowPack (list seed)`、元 where 0 に `ShowAtom seed`。leaf で `seed` を選び、実 `stone` seat は rigid mismatch。二つの impl の記載順を替えても選択する実宣言は同じ（元 ordinal は追随）。別版に**もう一つ実在する** `ShowAtom seed` を足せば曖昧。補助 wire だけで競合を隠せない。 |
| `my result = [loop 0].keep ()` | `μ = {next: μ}` を binder が捕捉するだけ。外側の list は戻り道に乗らず、payload に入らないので選択できる。実行時の停止を意味しない。 |
| `my result = [loop 0].show_pack ()` | 外側からは同じく payload を捕捉できるが、元 where 0 が `ShowAtom μ` の実根を要求する。そこで初めて厳密な実 self-return があり、候補の選択より前に K2。親の根、別の ordinal、単に到達可能な循環と入れ替えない。これは A とは別の具体的な診断対照。 |

この形なら「リスト上の成功」だけにせず、元 where を経由した選出と、同じ payload を捕捉するだけ／実際に調べる場合を分けて確かめられる。literal where の親は一候補だが、**子は二候補を実際に読む**。初めから選択候補一つを入力条件にしない。

## 案2: さらに literal の関連出力を一欄だけ通す

案1の role・impl・where を維持し、[§6.1・6.3](../../spec/06-roles.md) の `type out`・`type out = …`、明示された `where 'a: Label(out = 'r)` の名前つき出力を加える。単項の `Label` と `Label (list 'a)`、例えば異なる二つの rigid leaf にそれぞれ一つの closed named RHS、親では leaf の出力 `'r` を自身の RHS にだけ使用する。出力の一致は**選出後**に元の出力位置への等式として書き、出力で候補を絞らない。親の method は同じ局所式族から一つに限定し、where の型付けを手書きの B6 で代用しない。案1の Keep/K2 対照は残す。追加の対照は同じ head に異なる期待出力を置いた版（同じ選出の後でのみ不一致）と、where を片付けてからの正当な release。未完の出力では grant を出さない。

除外: associated RHS を直接投影する糖衣、default、出力の入力への逆流、出力循環だけで head を決めること、複数子・任意の signed/row。明示値出力があるので C557 の GD₁ をそのまま使えず、独立な一欄の宣言検査が先に要る。C562/C564 の出力経路を空にしない利点はあるが、B6 の実 typed 接続と G04 の release 時の同一 issuer/grant の復元を一緒に持つ。**最初は案1がよい。** 純粋な source-to-report の受入から始め、出力の意味論で二つ目の実験を増やさない。

## 現行 parser で読める部分と未検査部分

`integration/m1-final@7c703ec935075e268321f18e418db09ac4fc8e25` の [yu-syntax の宣言 parser](../../crates/yu-syntax/src/declaration/) と同 pin のテストを読んだ。[impl テスト](../../crates/yu-syntax/src/tests/declaration/impl_decl.rs) の `impl_where_preamble_keeps_repeated_prerequisites_before_members` は字下げごとの literal where と元の並び、[role テスト](../../crates/yu-syntax/src/tests/declaration/role_decl.rs) と [binding テスト](../../crates/yu-syntax/src/tests/declaration/binding.rs) は宣言の body、署名・字下げ本体・where の role application に使う形、[enum テスト](../../crates/yu-syntax/src/tests/declaration/enum_decl.rs) と [構文台帳](../../spec/parser-gaps.md) は宣言・record/list/path/application を確認する材料。案1の各構文は実装済みの種類で、parser 拡張を前提としない。仮の全文を `parse_file` に通した結果ではない。

案2の `type` 宣言・RHS と where の role application は既存の構文経路。名前つき引数が一般の type equality と同じ CST 経路を通っても、**関連出力として元書込み位置を与えることは parser の役目ではない**。特に where 内の `out = 'r` の組合せについて、この pin で recovery のない正確な CST を実行確認していない。最初の確認は各候補の全文を `parse_file` に渡し、Error/Missing/Invalid と recovery が無いこと、宣言内の where・member・RHS それぞれの直接の親と元 span が保たれていること。読めない場合は parser に手を入れる前にその組合せを切り分ける。

## Lowering の出力と、既にある段への接続

同じ一つの元ファイルから、まず **構文・束縛・元位置の tape** を作る（宣言 span、binder、呼出し、where 命令、rec RHS、候補の元 registry ordinal）。次に別の型付け・制約生成段で、対象の小さい式から **同じ source の TypedInput**（元 request、位置、実型付き式、制約、元出力先）を作る。元 tape の row を checker の report から逆算しない。明示宣言を検査して同じ current の **CheckedTable** を作り、出所の対応を証明して **OriginalFiniteSourceStage561 / StageCorrespondence561**、必要なら既存の **SourceLedger502 / ExactFor** に下ろす。同じ tape と制約から候補全件の順序付き mark、実 where 木、端点 graph、親子の供給表、**同じ FullProblem、報告と finite wire** を作る。入力として許すのは出所付き表面構文だけで、証人・型モデル・選出済み表・root safety を受け取らない。

| I-109 前提・接続 | 案1で入力から外すもの | 案2で増えるもの／残る限界 |
| --- | --- | --- |
| GD₁ → 同じ current の CheckedTable | C558 の named shell、元宣言／where ordinal・capture support の正の wire を列挙し、宣言チェックと表の対応を別に証明。list と nullary enum の mode/arity は実カタログから。wire なしを宣言拒否にしない。 | 一欄の signature と出力の決定性を独立に証明。GD₁ の「出力なし」を削らない。 |
| G04Entry / C560 | 根・元 ordinal・候補の guard は実有限 graph から生成。案1は旧×旧の `check_full_flat` 経路を第一候補とする。下の複数 seat の接続が必要なら既存分岐を編集せず、その保守拡張を明示する。signed lane は呼ばないため、その古典的証人も continuation も A の前提にしない。 | authored/release を使う経路だけ、元 tape・raw 位置・現相の完了印と grant を照合する具体的な有限 continuation を作る。G04Entry の存在証明だけでは実行できない。 |
| 元 SourceLedger / C562 | 実 RHS・元 clause span を独立に読み、TypedInput との対応を lowering 補題で証明。選出・拒否から tape を埋め直さない。出力・release 列は構文上空で、一般の発行条件を外したとは数えない。 | 実 typed RHS・既出出力先・write ordinal・issuer・完了印を先に記録。phase を無視した grant や未完了 write の作成を禁止 (I-103)。 |
| G07/G08 / C564 | G07 の勝者欄と本体欄は同じ元 key の有限表として別々に走査できる設計。A の存在だけには古典的な共有供給で足りるが、lowering のデータ本体と候補探索に古典的 choice を流し込まない。G08 の plain 登録を必要箇所で使い、関連書込みは空。 | 先に一つの有限 catalogue を固定し、元選出と独立に選出後の body/where/B6 を保持する。C564 は一般に全報告を走査する実装ではない。 |
| G03b と実 K2 / C565–566 | 一つの単純な相のまま、実 root と実 nonvariable 位置を調べる。C449/C450 の元位置・cut、C496 の根検査、C566 の有限端点歩道の考え方。二兄弟の centerPair は無く、固定 G03b をこの案でも閉じたとは言わない。 | 出力の後も inspected head を勝手に更新しない (I-104)。実 phase が変われば after を読み直す。C566 の同じ authored RHS の二子の命題を、release 一般へ流用しない。 |
| G05/G10・既存 report 入口 | 呼出し側の全 visible seat を読み、実根の K2→必要な site→三値 mark→選出を区別する。子の rigid rival には [G10 の完全な mark 列](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G10Election524.lean) の局所結果を参照。 | 両案とも **同じ元親と複数候補を持つ子の report を既存入口で再生する接続** は未証明。C449/C450 の singleton 部分を多候補へそのまま引用しない。既存 Bool を変えずに再生できない場合、派生の有限 branch を明示し、旧 Bool 保存とその branch の独立意味を証明してから A に使う。 |

## 最後の定理の形（説明用で、まだ定義しない）

対象領域は **元テキストに対応する小文法のソース**（または同じテキストと span を往復する独立構文木）、その**実呼出し出現**。意味側は §6 の独立した選出規則のこの断片への制限。範囲判定は文法・名前束縛・arity と可視性だけから決め、成功例の whitelist でも、`Ready` や `check = true` の別名でもない。入力を独立構文木にする場合も、その bytes/span との同型は定理側の小さな解析段で示す。Rust の crate との全域形式同値は別目標とし、「この Rust parser が正しい」と仮定して A を閉じない。

~~~~text
任意の文法内の source F、F 内の実呼出し q、辞書 d について、
  独立した source 規則で F, q が selected d なら、
  実行する lowering(F, q) は同じ full-context P を返し、
  ある report r と有限データ w が存在して、
    r はその同じ d、元候補 ordinal、元 where 木、元 body と順序付き writes
    を持つ独立な ExactSelectedReport であり、
    採用した実際の checker P r w = true。
~~~~

文法内・実 span は source 領域を指定するため、`selected d` は A の意味上の含意に元からあるために残す。どれも checker 中間結果ではない。**別の仮定は残さない**。独立な型付け・実候補判定・元 tape 対応・対象範囲の model transport は補題として証明し、`CheckedTable`、`SourceSupply522`、signed continuation、実例の選出木、適合モデルの存在、正の cut を caller の仮定にしない。source の選出が実際に存在する例を最後に核で確認する。これは A（同じ辞書の正確な報告が一つ）であり、B（指定された全報告）や全診断完全性、全 solver 停止、実行プログラムの停止ではない。

## 仕様の問いを増やさない K2 の境界

I-108 の区間比較 `[a,b] <: [c,d]` は実端点の `a <: d` と `c <: b` に分ける。案1の list は同じ実 centre を持つ point を使い、固定の閉じた構造型の実辺のみを出す。とくに直接再帰について、元型付けがまず片向きの下界を生成するなら、その一辺から無条件に等式を作らない。元の再帰 binder/RHS の型制約と、この式族の最小の観測 head を独立な規則から導き、正則型の解や phase の対応を確認する（[§10.21](../../spec/10-inference-core.md)）。その接続が証明できるまでは例の K2 を実装済みとも、固定形で任意の fitting model が同じ有限 graph を持つとも数えない。unused の位置を歩かず、nominal body を開かず、新しい区間・中継・ambient 被覆を作らない。上の K2 対照は**元にある `next` 一辺**が同じ実 root に戻る。成功側は実際に調べる有限位置だけの non-return を示す。payload が循環に到達することと、調べた根そのものが戻ることは別。

この二案の正例・指定する K2 対照は、自由な型モデルの選択で**別々の戻り道が現れる**事例を対象にしない。固定形で model 解釈と実 graph が対応することは、後の証明義務であり、C566 の raw option equality からは出ない。もし許した構文で対応が破れたり、全モデルごとには戻るが同じ実経路を取れない例が出たりしたら、いまの I-107/108 を変更せず、まずその構文を課題として分離し、必要になった時点で遅延案を先にした質問を出す。今周にその量化を選ぶ理由はなく、別質問ノートは作らない。
