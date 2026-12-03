# 次の S3 の入口の設計メモ（C599 では未着手）

S2 では正準元ファイルと実 call の番号から二つのアドレス全列と原文の出力予約を得た。
S3 は選出前の「原文の宣言をどの typedDecl / typedWhere にするか」を扱う。まず
最新 inbox を読み、実装や証明より先に、この段の命題を別名の Prop として固定する。

- 入力は元バイトと構文・名前束縛の事実。独立な宣言列は実文番号と prefix の impl 件数を
  直接読む。lowerer が出した registry、候補の一意性、既に選ばれた role、適合モデルは
  仮定にしない。曖昧なファイルにも元宣言はある。
- 各 role の本来の定義位置と各 impl の普通の head を結ぶ。where の普通入力、出力欄の
  literal 型または名前付き binder、同じ impl 内の RHS と where のつながりを、
  C597 の直接親と C599 の readReservation の実 source/kind の位置に結ぶ。
- C594 の宣言内 binder 番号 outBinder と C598 のソース上の予約 ID は別の層。
  数値が同じことを前提にせず、宣言位置と binder が実在する条件を明示する。現行の数式では
  outBinder 7 = 24 = key 8 なので、宣言をまたいでこの番号だけを global key にしては
  いけない。実重複例の二つの where 予約 ID は 67 と 69 で、元の owner も異なる。選出された
  適用の書込み枠をこの段で割り当てない。
- 正例は実 seed の名前付き where（宣言内 binder が実際に使われる例）と、出力のない Keep。
  同じ綴りの二つの where は元の文番号で区別する。期待出力を後で突き合わせると
  不一致になる原文でも、宣言の型付けは通るべきで、ここで候補を外さない。
- 最後の C594 I-116 の SourcePacket が求める普通方程式・区間所属・raw アドレス部分と
  S2 は C599 で比較済み。I-116 は区間の所属しか要求しない箇所があるため、全順序の
  証拠を失わない書面側が必要なら S2 の順序をそのまま保つ。既存の固定最終命題や
  案1は変更しない。S3 の後に主型・§6.4 の選出・K2、出力等式は選出後。

### 先に照合する現行契約

固定の GeneralDeclarations (blob c47200315f1cc45baeeba75596758e5cb6e843bc) の
DeclarationChecked には Signature / Identified / Produced / OutputOnly / Scoped /
ConstructorScoped と、CountsCovered・Smaller・ConservativeSmaller・StableSmaller
が別々にあります。構文が通ることだけで全フィールドを満たすと数えない。
この断片の where は普通の list head にしかなく、引数はその内側の binder 一つ。
その形で変数の出現回数と head から child への減少を別々に証明できるかを確認する。
nominal enum と list の constructor arity、role の一引数と out 有無は元文から作る
catalogue の別の義務。選出の結果や後の出力等式をこの catalogue の条件にはしない。

独立な定義では where の clause id と named equation id に実 prefix の開始位置を
使い、OutputBinder の (clause, equation) はその同じ本来の RHS を指すと述べる。
現行 schema の typedDecl / typedWhere が返す数値との一致は証明する側。候補メニューや
Packet を入力しておいて、その values を出力と照合するだけの命題にしない。

### 実 seed での位置の読み合わせ

既存の typedDecl だけを読むプローブで、seed の親宣言は普通の入力 [23]、
出力 binder [24]、where 句 ID 293、where の出力方程式 ID 315、impl の
関連出力方程式 ID 334。Rust の元記録で where RHS のトークン範囲は
315..317、先行空白を含む生範囲は 314..317 です。従って型付き方程式 ID の
315 に予約の生範囲開始 314 を使わない。C599 は S2 の側でこの二つの範囲を
区別して保っています。literal rose / azure の対照はどちらも where ID 293、
方程式 ID 315、binder は空で、後続の関連出力位置だけ 336 / 337。
出力のない Keep は普通の入力 [25]、出力・where・関連出力は空です。
これは将来の検査で比較する既存参照値の読み合わせで、新たな S3 証明ではありません。
