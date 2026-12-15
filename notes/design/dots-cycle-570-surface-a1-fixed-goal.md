# C570 / I-111: 案1の固定目標と段分け

対象は出力なしの一段 literal where。固定元は integration/m1-final a0ee4719731782d06a8b736232a832d9dc2c5351、inbox 97fc49a9e6cfce0982d7bea37218ae560701e05b。[C568 提案](dots-cycle-568-surface-nfr-proposal.md)、[I-109 受入照合](dots-cycle-567-i109-acceptance-map.md)を引き継ぐ。I-112 の新規則も同じ周から適用し、二つの実 source を使って入力域が空でないことを検証した。固定した主命題の証明・lowering・新 checker branch の実装はまだない。

## 固定したもの

[SurfaceNoFalseRejectionA570](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Goal570.lean) は一つの計算する runner の存在。任意の範囲内ファイルと実呼出しで、独立な source 規則が辞書 d を選ぶと、runner の実 lowering が返した同じ packet に対し、d と元位置を保つ有限 report/wire があり、実 Bool が true。新 branch の soundness も結論の連言とした（任意の入力 report/wire に対する true から元の選出・位置を復元）。これらを caller から供給しない。任意の正確な report に対する B、診断の完全性、全 solver の停止性ではない。

- **元入力**: UTF-8 元テキストと独立の located grammar。正規形の行組み、単一ファイル、出力なしの単項 role＋unit → str の receiver member、バインダ型の unary list head または rigid な nullary enum head、明示文字列 member RHS、literal where は高々一つ。呼出しは一件、直接再帰の定義は高々一つ。再帰関数の int パラメータ、同じ bound 名の自己呼出し、一フィールド RHS と、呼出し側の一要素リストを別々に持つ。C568 の型・role・local binding の名前には固定しない。名前束縛・arity・同じファイル内の可視性と、元の文字列・span の対応だけで範囲を決める。Rust parser が成功したことを scope に入れていない。同じ head の複数の実 impl も scope 内。
- **独立の選出**: 全可視 ordinal を読み、root の list head、literal where が到達した既知の rigid 子とその全候補、選出の一意性を別々に記述する。plain capture は再帰の payload を構造的には読まない。再帰 payload を rigid 子が実際に読む枝を成功とせず、読めないことを mismatch や K2 の証拠にしない。どの場合に既存の正の仕様と一致するかを S2/S4 で照合する。K2 拒否は正の A に含めて証明したことにしない。
- **同じ P**: packet は元ファイル・呼出し位置を保持し、既存 FullProblem の元 occurrence、関連出力なし、実全 registry の宣言・head・where（0 番、元 byte 位置）を照合する。raw の role 観測状態は source 由来の行だけを両方向に許す。再帰は RHS ≤ return の一方向。本当に同じ return を受け取る呼出しの alias は両方向だが、return ≤ RHS をそこから作らない。独立した型付けと呼出しの annotation の検証は S2 の義務。
- **同じ report/wire**: 実辞書、root/child の別々の元 ordinal、where の元位置、body の bytes/span、順序付き writes（構文上空）。全可視列の三値 mark は元順で、receiver の raw 行を実番地から読み直す。型モデル・完了証明・選出済み表を wire に入れない。終了 Bool は既存 check_full_flat の旧組を定義上そのまま呼び、新 source 組だけを分離する。新 branch にデータを渡すには、以下の正当化が必要。

## I-112: 実 source で固定命題に適用

[二つの正例](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Positive570.lean) は元の完全な bytes を保持する。seed の例は ShowPack（元 impl ordinal 2）から literal where 0 に入り、ShowAtom seed（ordinal 0）を選ぶ。stone（ordinal 1）も同じ可視範囲にある。Keep の例は実 recCall の payload を plain binder で受け、子なしの Keep（ordinal 3）を選ぶ。両方とも SyntaxScope・実 CallAt・独立 SelectsDictionary を同時に証明し、固定した Prop の含意へその三つを適用した。仮定しているのは今後証明する主命題そのものだけ。parser が元表記を無 recovery で読んだことや、実 lowering/checker の終了 0 を主張しない。

## 次の段（段名と入出力。各 Prop の固定・証明は将来の別周）

| 段 | 目標の形 | 外れる先渡し前提 |
| --- | --- | --- |
| S1 元位置と scope | 全ての正規形 scope 内 source と実 call について、生成 tape は独立 grammar のファイルを復元し、元 statement、役割・impl の全可視列、literal clause 0、body と call の UTF-8 span を同じ byte 列へ往復させる。競合する impl も同じ順・数で残す。 | 元 event tape、位置対応、手で渡す visibility。parser との CST 対応は gap が解消した枝だけ実行で追加検証。 |
| S2 独立型付けと raw constraints | S1 の actual tape に対し、元の unit/list/enum/recursive call の独立型付けが生成した同じ typed occurrence と raw 行が両方向に一致する。関数には元の int 注釈を読み、自己 binder と RHS を別 slot にして片方向の下界を生成する。実 capture で十分な場合と、where が観測 head を要求する場合を分ける。 | 手書き TypedInput、既知の head、caller の適合モデル／root safety。K2 対照の観測 head は §10.21 の独立な正則型の接続が得られてから数える。 |
| S3 宣言の検査と同じ元 stage | S2 の普通の状態に対し、全 visible declarations を GD₁ の finite shell で検査し、原 registry と同じ source ordinal の CheckedTable、C561 OriginalFiniteSourceStage と StageCorrespondence、必要な元 SourceLedger の空出力側を構成・照合する。「正の wire がない」を宣言拒否にしない。 | CheckedTable、prechecked head、外付け SourceSupply522 の宣言・原表部分、別途与えた ledger。旧 C562/C564 の署名・発行部分を閉じたことにはしない。 |
| S4 全候補・where・実端点列と report | 同じ P の全 root/actual child seat を列順に追い、元の match/mismatch/blocked を independent rule で反映。literal child の元キーと実 body を読む。K2 が必要な位置の帰路と単なる到達を区別し、I-108 の端点分解だけ使う。C449 の list capture と G10/C524 の完全な mark 列を使い分ける。C450 の singleton child replay で二候補を済ませない。 | 選出済み表、row ごとの勝者・body 証人、source 外の K2/path、checker が受理した結果。既存旧 Bool を変更しない。 |
| S5 合成 | 一つの実行可能な runner が S1–S4 の同じ source/packet/位置でつながり、元選出 d から正確な report と有限 wire を作って Bool を true にする。受理された任意の新 branch report の soundness も独立な元選出へ戻す。 | 上段の中間型・補題を呼出側から受けない。 |

S2 は現行 [§10.8.2・§10.21](../../spec/10-inference-core.md)、S3/S4 は [§6.1–6.4 と章末の K2](../../spec/06-roles.md) と I-103/104/107/108 を基準にする。区間は実端点へ分解し、unused は読まない。新しい区間や ambient の中継、signed lane、G04 の古典的 witness、G07 の古典的 supply、実装データへの選択公理は持ち込まない。モデルごとの帰路と共通の一本は選ばない。

## I-112 の残りの被覆

- C561 の「位置だけで著者由来になる」問題は S1 で元テキストの所有者とイベント種別を付け、S3 で同じ raw 行の原始イベントに照らす。未完 output payload を位置だけで authored にしない。
- G05/G06: S1/S2 の元 binding・観測語彙・既知／未知の原本被覆を S4 の各読みに渡す。外から空の allowed/known を渡さない。
- G10: S3 の全登録と S4 の全 mark 列を同じ ordinal で照合する。all-none reader は seat を消さない。
- G16/G17: S3/S4 が実際にある全 route と子・保留位置を列挙。この断片の型付き出力 route は空だが、同じ出力なしの real root と literal where の被覆は必須。一般の二経路や off-table 到達を閉じたことにはしない。
- G18/G19: S3 が元カタログを作り、S4 が同じ元 source での成否を出す。この出力なし断片では関連書込み・merged output conflict は対象外で、caller の conflict bit を受けない。

次周は I-112 の順序に従い G13/G14/G20/G21 を一つの修理段として新しい名前で固定し、実正例と適用を作る。最大3周の後、未完は名前をつけてから S1 に戻る。旧命題とこの最終 Prop は書き換えない。

## Parser の切り分け

[C570 の実機報告](../handoff/dots-cycle-570.md)の通り、仕様表記の grouped whitespace application に gap がある。表面文法は今回承認された四本の表記を維持した。対照の list('a) が CST を保って通ることは、仕様を書き替えたり、括弧つき空白適用と型意味が同じだと確定したりする根拠ではない。CST の修正はこの branch では行わない。S1 は独立 AST と bytes/span の照合から始められる。
