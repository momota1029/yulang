# I-123/C629：固定前の合成 guard の照合

I-121 の真の release、普通の等式での再取得、単一直接再帰、§10.21 の実求解、K2 先行の `label` / `keep` と、I-122 の一つの投影、単純 default と同名の明示優先を、**一つの原本・一つのパーサ・一つの実行器**で扱う。入力は UTF-8 bytes と実出現だけ。C627/C628 の checker 二つを並べて成功させたことを合成とはしない。両旧目標の固定 blob は触らない。C627 独立監査は scope 内で通過、C628 の独立監査は未確認。

### 合成で新しく通る二つの経路

- `label-default.yu`：同じファイルの生産者で LeftLabel の型・本体を省略して role の default を取り、RightLabel は両方を明示。nominal の `rose::one` を実 release し、`[loop prepared].label ()` が読む。Label の**達した where が投影を持つ**（`where 'a: LeftLabel` と `type out = list 'a::out`）。同じ where の子の named equation `out = ?fresh` を生成し、元 holder と RHS・where span を記録する。input は書いた `'a`。下流の入力が構造的再帰型なので fresh K2 が先に拒否する。予約は残すが、その子の候補を調べて出力を書いたと偽らない。
- `keep-explicit.yu`：単一の投影を生産者の追加関連型 `witness` に置き、その実 where の LeftLabel は明示型・明示本体がそれぞれ default に勝つ。同じ原本の RightLabel は省略して default を取る。その左側の入力は ground の seed なので、投影の named equality の専用変数を書き、**そこを読んで** list の追加出力を書く。主となる nominal 出力と一件の release は独立の物理番地を保持し、同じ書かれた左 where から得る。後続の `keep` は再帰型を捕捉しても循環上の item を調べない。従って選出できる。もし `keep` 自身の ordinary where を同じ循環 item に置いたら、spec §6 により `label` と同じく拒否になる。成功版の where を循環 item に置いたと主張しない。
- 投影は各原本に一件だけ。二つの枝で配置は異なる。拒否する原本の投影の実出力は未完了、選出する原本の投影は完成。この区別は仕様判断ではなく、同じ規則の二つの入力。二つの holder、修飾・循環投影、任意の再帰・本体、追加の release は切断外。地上往路と構造的再帰後続を別々のパーサで継ぎ足さない。

### 実行の欄・選択・guard → 書かれた独立な証拠

| 実際の経路 | 固定前の照合と対応する独立な欄 |
| --- | --- |
| UTF-8、最終 LF、role / impl / enum 宣言順と一ブロックの recursion、末尾の連続する二 call。role type の同名既定、method signature と default 行。impl 名・head、plain 及び名前付き where、通常・投影 RHS、optional body。出現は末尾の実 q。全体を respell して照合 | `Canonical` の bytes・q・全 lexical fields、decl の renderer と actual recursion/calls。パーサ成功は仮定しない。二つの fixture の日本語リテラルの UTF-8 byte span を確認。 |
| ordinary root tape は唯一の role 宣言の method と list head、child tape は role 名と nominal head だけ。負の席も並べる。ground producer と両 child について唯一の hit | `RoleWritten`, `SeatWritten`, `TapeWritten`, `Wins`。同名 method の安全な list root を加えた例でも不成立の候補を隠さない。 |
| producer の singleton、入っている enum の tag、二件の名前付き where、同じ普通の変数・出現順、実 impl と role、signature は主出力、地上親の本体が実 nominal constructor、default 本体なし | `ProducerWritten` の singleton・`EnumWritten`・親/子の行と binder・field・constructor・`LeafWritten`。 |
| 子の空 where、role の一つの名前付き member、type default の閉じた enum と実 enum tag/row。明示 type は同名の閉じた型で、欠落時だけ default。上書きされた default も閉型 | `TypeWritten`, `MemberWritten`, `DefaultClosed`、明示と省略の分岐、実役割または impl の type RHS site。role にない member、異名の明示は通さない。 |
| `str` の宣言と role の default が同名リテラルであること、明示 method も同名リテラルかつ優先、欠落時だけ role を使う。後続 body にも同じ規則 | `BodyWritten`, `DefaultString`、role/impl origin の別々の row と UTF-8 body site。上書きされた default の guard も含む。 |
| 両子の名前つき実値を得て先着の変数環境へ入れ、二つの where 期待値と親主 RHS と同じ型になることを検査。実 constructor はその名/tag | `ProducerWritten` の三つの `Reads` と定義域制限、`EnumWritten`。同名変数に二つの違う結果を入れて順を隠さない。 |
| 全宣言中にただ一つの投影、親・出力 ordinal/名前・投影元 binder・member。head binder に一致。実 where の role に member があり、holder 候補は一つ。名前付き where が既にあるならその member と一致 | `ProjectionWritten`, `HolderWritten`, `ReservationWritten`。配置、ordinal、元 where 全体、元 RHS の byte span、role 行は別々に復元。 |
| 合成の named output equation、名前なし入力は元の binder、子 ordinal と member、専用 generated (8N+i)、出力 (9N+i)。producer の配置は第二出力と role 側の二つの宣言がある場合のみ。選んだ左または右の子の出力名と role 行が holder と一致 | `ReservationExact` の `namedEquation` と `ProducerProjectionWritten`。暫定の associated eq を普通の型 alias と同一視しない。scope を選ぶ入力に生成変数を含めない。 |
| 成功側で生成先へ実 nominal 値を置き、物理セルを `known` で読み、追加 list 出力を書いて状態へ適用。拒否側は生成先も追加出力も書かず予約だけ。通常の三つの write、release issuer/完了 | `ExtraWrites` と `ExactRelease`。同じ left/right の source witness、三 write の各位置、issuer と完了印。 |
| 実 direct recursion の self callee、formal binder、実後続が producer の結果を引数に使う、shadowing 排除。先に完成した nominal release を新しい argument slot に普通の等式でコピー。annotation の実 enum と同じ、現在 phase-1 grant、use の実 byte span | `I121.WrittenRecUse` を actual names/rows に適用、`Authored` の annotation、`ExactRead`。release grant を前提にせず、片方向の lower/upper をコピーに使わない。 |
| 実 §10.21 solver と coalesced item/return layers、raw の片方向 RHS と真の item/return 等式、到達可能な最小 graph、実 field/RHS byte sites | `ExactFreshGraph` は C627 の独立した exact graph 形を再利用し、byte sites だけ真の拡張原本で読み直す。投影予約・実出力・default は solver の raw edge を増やさない。 |
| 全 head hit を順に inspect。plain case は scope と outputs と role assoc が空で root だけ、projection case は一つの where/一つの出力/role member、実 projection site と完全一致し、実 child endpoint も要求 | `DemandWritten`, `DemandsWritten`, `writtenRoot`, `writtenItem`。首位同順位の勝者を K2 の前提にしない。 |
| fresh graph 上に非空の戻りがある実 inspected endpoint のみを issuer/owner/phase つきで記録。K2 判定後だけ `selected`。keep は ground projection が書け、後続 projection はないこと、拒否は ground projection と両立せず、一つの後続 reservation を記録 | `PhaseWritten` が独立な source shape/全候補で分岐し、`ExactWire` が実 child の genuine return のみに一致。投影用生成変数を中継にした偽の戻りを通さない。 |
| bytes と occurrence から再計算し、report と wire の全欄を比較 | `ScopedCanonicalProjectionRecursiveReleaseI123`。forward は任意の独立証拠から wire を製造、reverse は任意の受理から独立証拠を回復する。固定や実行例の成功と、全称両方向の成立を区別。 |
