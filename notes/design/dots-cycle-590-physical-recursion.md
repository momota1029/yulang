# C590 | raw 制約と正則型を同じ元呼出しで区別する

元 File が従来の SyntaxScope 内で実呼出しを持ち、再帰 operand と
一意の書かれた method があるとき、独立に typed prefix を検査し、
同じ emitted Tape から元 packet・正則モデル・後段の root router を追う。
実 property の記録 ReplayedJoint はこの同じ packet の raw equation 1、
元順の interval 3 本、receiver と payload の別番号、実推論呼出し、実候補行と
OutcomeFits を一緒に持つ。caller にモデル、選出済み候補、K2 token を渡させない。

- 元 [loop 0].show_pack () と [loop 0].keep () は同じ raw 再帰成分
  (return 36, RHS 37, item 43) を持ち、36→43→36 は raw の alias。
  37→36 は下界のまま。生の辺に 36→37 はない。
- 解かれた匿名 record グラフでは payload の三座席がいずれも
  元の 'next' を通って 36 を指し、物理的に自身へ戻るのは 36 だけ。
  43 はその cycle と同じ観測型で、物理的には 43 自身に戻らない。
  wrapper の名義的な list receiver は別の観測同値類。
  元の解かれた K2 判定は匿名の同値類だけを regular と読む。
- Keep に元 where がないため正の File 入口が証明可能。
  ShowPack は元 where に達する。生の alias 戻りだけを理由に拒否していない。
- フィールドキーの UTF-8 桁列は単射。共通の番地や graph の形だけでは
  “next” と “tail” の指す記録型は同値どころかどちら向きも比較できない。
  同じ長さの正規ソースで実際に読める。Unicode の正規化や別名規則を提案しない。

固定命題 C570/C582/C584/C589、実 checker、raw solver、Rust のいずれも変更しない。
任意の nominal 型、複数再帰 binder、任意の K2 診断を一挙に保証するものではない。

対照として、記録だけに仮の 36→37 を加えた独立モデル集合を比較した。
同じ実 bottom は仮の集合にも入り、最小性や後段の見掛けだけを検査すると
この誤った辺を見逃す。一方、仮の全モデルは三スロットとも正則ループと
双方向に一致し、原制約では有効だった any などが失われる。
元 solver をこの対照へ差し替えて実行したのではない。
