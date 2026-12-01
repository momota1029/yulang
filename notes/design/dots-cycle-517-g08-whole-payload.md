# G08: 合流した payload を分けずに捕捉する（C517 開始）

正本は integration/m1-final@33ecb111、spec/06-roles.md §6.3
（「合流前の変数は…そのまま捕捉」「plain の型変数以外は…分割しない」
および 2026-11-08 の共変 box / 不変 list の確定）。設計 C443 の G08 行。
C416 の二変数・point・int・singleton・空 where/output はそのまま残す。

## 独立な判断と入力

- plain: その tag の平坦・二分木で書かれた複数の素の binder を、元の順で保持。
  実 source 上の同一 tag と、三座標で元行により読まれた**一つの** payload capture
  を照合する。全 binder（重複も順を保存）に同じ Capture を渡す。arm の値を
  取り出せる場合でも按分しない。値が Int だという制限は置かない。
- 宣言済み nominal: 元のモード証拠と合流先の引数を読む別 lane。既存
  `Joined`（承認済み unary covariant）は先例で、二個の旧証明を任意個に読み替えない。
  不変や分割した nominal の branches は plain lane に入れない。
  パーサで読めない形を言語レベルの型エラーとも断定しない。
- 意味の節は任意の Fit で同じ元の合流 payload を見る。合流が正当なことを
  表す元行／型付き構築と、捕捉配布そのものを分離。受理の証人は物理 locator と
  有限名データのみ。可視候補判定は既存の同じ tape と raw K2 優先に接続する。
  出力・where・辞書報告は元の導出から読み戻す。旧 G07 の仮定は、実際に
  旧 G07 チェッカーの存在を使う合成命題だけで `G07OriginalSplitSourceProducer517`
  として受ける。plain の局所捕捉にこの仮定は不要。

## 目標

1. 任意の同一 tag の元の導出に対し、plain／承認済み nominal の区別を
   保ってその同じ合流先を復元する。任意の有限数の binder と payload、
   arm 順・候補の元位置・生 K2 を保持する。
2. 独立な source 規則について exact Bool iff、全適合モデル、
   同じ selected tree／where／実書込みを保つ。両 lane の完全性を別に監査する。
3. まず plain の syntax/readback と、元の半開‐閉に依存しない slot の
   witness を一般化。実三 binder、非 int（同じタグの source に紐づく
   異なる二枝の合流）、三者へ同じ全体を渡す対照。arm 単独の slot の
   提出、同名型の非 plain head、元 occurrence の差替えは false。
   検証するまで閉鎖扱いにしない。
