# I-115 / 案2: 固定命題と段の順序

I-116 の監督側決定を後から取り込みました。以下の初版は対照として維持し、現行命題は末尾の追補を参照。

## 今回固定する対象

新しい `SurfaceNoFalseRejectionA594` を対象とし、受入済みの `SurfaceNoFalseRejectionA570` は変更しない。
単一ファイルで、実バイトに対応する正準表記だけを取る。一個の receiver・単要素 list（known enum / 注釈付き直接再帰）・一個の method・一個以内の literal where・関連型名 `out` 一欄。閉じた RHS は実 enum 名に限り、親の RHS で使える捕捉は自分の named where output だけ。同じ head の複数 impl は文法に残す。出力なしの Keep も残す。別の記法や一般 Rust CST の完全性は主張しない。

「正の元規則」は、まず元の全可視候補から名前なしの head だけで選ぶ。その同じ選出の後で閉じた leaf RHS と期待出力を比較し、成功した where の出力から親の RHS を読む。未完検査、後段不一致、root から K2 の実戻り、候補なしをこの正の入口の不成立だけで同一視しない。今回の `noPositiveTrace` は診断ではない。トレース上の release は同じ authored clause と同じ選出 leaf が片付いた後、元の親の書込みからのみ出す。release された値を別の普通引数へ実際に戻す downstream 呼出しはこの断片の外。

対象外: 直接投影の糖衣、default、出力から入力への逆流、出力の輪だけで head を作ること、複数子、任意の signed/row、一般 desugaring。

## 命題と受入境界

一つの runner がすべての source/call を扱う。入力側は `SyntaxScope f`（元 bytes・名前・arity・束縛だけ）、元 `CallAt f q c`、独立な正の `SourceAccepted f c s a`。選出済み表、供給命題、意味モデル、実行成功印は求めない。受理した場合には元のファイル・呼出し・実宣言に対応する同じ FullProblem、可視な head 候補の順序、実 RHS と where、実出力の順序と fresh な書込み場所を返す。普通の入力座標に名付き出力を混ぜない。

I-104 に従い、出力は**追加した行の後**で読む。書込みは元の選出 body / RHS span / where equation span を保つ。元の logical raw にその書込みの等式を追加して得る状態に適合モデルが存在することは、check の成立から示す**結論**であり、入力の仮定ではない。これは実状態の行政的な正規化を禁止しない; 実行状態とこの raw 照合状態の同値は別ステージで示す。

健全性はすべての受理側で上記を要求する。A は各元の正例に対し**一つ**の完全な報告と有限 wire を求め、任意の報告を通す B、全診断完全性、全 solver 停止は求めない。実コードへの接続、比較の full-carrier 健全性、追加後のモデルはまだ証明していない。固定命題の完全な入力前提を満たす元例に実際に適用する補題は、この命題を仮定してその例への結論を得る補題であり、固定命題そのものの証明ではない。

## 段の対応（各段は固定から3周）

| 段 | 案1から再利用できるもの | 案2で閉じるべき一つの境界 |
| --- | --- | --- |
| S1: 元入力と位置 | C574 の元 owner、UTF-8 順序、C591 の実 token、C593 の分けた証拠 | role の `type out`、impl の RHS、where 名付き等式を直接の親に結び、別の owner から貼らない。独立 syntax と同じ tape。 |
| S2: 普通の型付け | C576 の named enum、list、直接再帰の raw が片向き | 出力を普通制約へ入れない。別スロットを起源付きで割当てる。| 
| S3: declaration/段 | C578–579 の ordinary registry と元 where ordinal | 1欄の `typedDecl/typedWhere` の正確性、独立 CheckedTable 検査、実 output binder と原本を結ぶ。GD₁ の出力なしを弱めない。|
| 正則求解・選出/K2 | C582–584 / I-114 の実解、raw K2、元候補順、観察しない Keep | 出力欄で候補を減らさない。再帰 where の実ルーターの接続は後段; 正の欠如を K2 と数えない。 |
| 書込み / release | C562, C564 の元 phase/event と G04 の grant 意味 | leaf の写し込み→子方程式の読取→where 完了→親の出力→release。前側の読みと post モデルの export を区別し、証拠を呼出し側から受け取らない。 |
| Positive wire → A | C585–588 の一つの完全な report と固定原本 | named-output 実同値で同じ FullProblem を読み、全部の条件を合わせて新しい A を閉じる。旧 checker に false-positive を追加しない。 |

最初の次段は S1 の独立な直接親と元 span。後段の未閉部分を仮定で隠さない。I-103・I-107・I-108・I-114 のガードを維持し、既存 signed レーンを使わない。仕様節 §6.1–6.3、§10.21、案2の提案に照らし、意味決定を新設していない。

## I-116（C594 後半、現行）

統合先が `c86329001bf87fb3d9283efadb07f925c7b97124` へ進み、I-116 を読みました。案1の命題は不変、上の `SurfaceNoFalseRejectionA594` は初版の対照です。現行は **`SurfaceNoFalseRejectionA594I116`**。この断片では receiver が既知の単要素 list なので、§6.4 は同名 role のうち普通の list head を持つ impl のある role だけを候補にします。別の `Spare` が宣言だけ、または名目型の head だけなら選出は変わりません。list head が二つの role で合えば曖昧です。出力は候補集合に入れません。

元文の位置を直接読む別の列挙で role/impl、元の raw 行と順序つきアドレスを定義しました。公開検査の入口はファイルと呼出し位置だけを受け、元ファイルから lowering し直します。正確な報告との iff には raw の全アドレスと空の事前 steps を含め、6 件の名前付き出力の書込み・settle・release は別の phase trace とします。実装する runner、post-write の実割当て、完全な iff や最終定理の証明はまだありません。
