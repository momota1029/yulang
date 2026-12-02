# C589 | File の受理条件を元の構文だけで読む

`WrittenFileReference f q report wire` は、C570 で固定した Scope の中で
次の条件を要求する。Scope、実呼出し、元の一意 method と元親 impl、
独立の選出・報告・mark の関係から、受理された有限データが正確だったかを読む。

- root/child ordinals は独立に選んだ元 registry 座席。子があれば元親の
  literal where に書かれた role と元子の role が一致。子のないときは where も空。
- root と child の候補番号リストは、RoleName が該当する**全**元 impl 座席で、
  読んだ順序のまま。不一致候補も捨てない。実際の mark の意味は元の読み取り述語。
- receiver は元の raw 行 0。rawAddresses はすべての元 raw 行を元順に列挙し、
  steps は空。元報告の body は親・子それぞれの source ordinal と本文 byte 範囲。
- この定義に FullProblem, Packet, lower, typed stage, maker, checker は出ない。

`original_file_gate_iff_written_file_reference` は、この参照条件と
元の `checkOriginalFile588` の source/source arm の相互導出。証明で使う橋は
Scope から役割名ごとの元宣言の一意性、独立 WholeRegistry の各欄・順の一意性、
元候補の roleName と実 role ID による照合の一致、同じ Where span と子本文、
元の raw equation 列と物理 raw 列の完全一致。独立参照には runtime Packet を
渡す前提がない。旧 lower/checker と旧 A はどちらも変更していない。

元 seed (選ばれた literal where と子本文あり) と再帰 Keep (出力なし、既存の
正則求解のあと where を要求しない枝) の正例を、元の ordinal と各 span、候補の
順序と mark を直接読んだ証明書で構成した。受理を仮定して参照条件を取るだけで
なく、その証明書に完全な converse を実際に適用した。source arm に関する定理で
あり、legacy は既存の flat checker への forward 定理を別に持つ。K2 を含む
すべての拒否の理由や、Rust の構文・型検査との全域同値を主張しない。
