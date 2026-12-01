# G07: 値の完全性と、選択木の次の入力境界

- データのみの値側 wire は二つの最終位置つき path と、その境界の長さ。
  各区間の先頭は宣言・引数の実セルを照合し、継続する名前は物理 RHS
  からだけ読む。公開済みだったかは物理スロットと owner の双方で判定。
  width / exact / 未展開 RHS を混同せず、未展開 RHS から closed residual
  の文字列や新しい名前は作らない。raw K2 と flat の入口は同一の旧関数。
- 名前がある場合は lower / actual / upper それぞれで、閉じた元 spine、
  その同じ名前を指す literal split、捕捉済み residual の物理行の
  三つを別々に照合する。残部と値が同じでも別名 22 は実名 21 の代わりに
  ならない。書かれた clause の ordinal / id・argument ordinal、実 child
  occurrence と実 child capture の三座標も照合する。元の frame が与え
  られた場合に限り、C507 の順序つき where tuple を再生する。
- 値側の完全性・健全性は、I-103 の新しい SourceSupply507 を破壊せず、
  実際に与えられた SourceLedger502 に対し、独立な元の判断との iff。
  選択側はこの入力 receipt だけで選択されたとはしない。C508 の
  checkResidualScope508 は選択元データを持たない部分入口で、選択報告を
  受け付けない。これは未完成の checker であって、仕様の新しい拒否ではない。
- 残りの主入力: 実 candidate tape / elected frame を特定し、すべての
  元の where 子から選択木と ordered writes を再生する一つのデータのみの
  protocol。GeneralNode は head と元 RHS の型を与えるが、出力が
  元の target に残っているという行はそこから取り出さない。
  ActualFixedRowsTree508 は実 request/frame/ordinal/output そのものを指す
  全 retained rows、あるいは旧 ordinary の正に同じ式を示す資料。
  この資料がある場合（または元の全 request に出力がない場合）に限り、
  元の木と全 FitsFull に対して辞書の意味を得た。全ての frozen
  ExactResidualReport508 .selected がこうした資料を既に持つとは証明して
  いない。次は actual output retention を既存の元 event から供給できるか
  を検証し、供給できない場合は同じ exact report と真の反例モデルを先に
  構成する。frozen G07Goal を弱めて閉じない。
