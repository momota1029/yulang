# C579 | S3b 入口: 元 receiver の名目引数と literal where source

I-111/I-112 のため、C577 の静的命題（そのまま）と C561 の動的 authored input の間に、意味を選ばず独立に観測できる小さな境界を置く。

- 入力は C574 の tape。C576 の receiver 方程式の物理連番 0 で、左辺と unary nominal constructor が実 call の receiver slot と list constructor に一致するとき、その子変数を実際の右辺から読む。右辺の任意箇所から等しい式を検索しない。C578 の静的 stage の where seed ごとに、親 impl registry ordinal と元 call に書かれた method に対応する role を照合する。候補が複数なら各行を保つ。GD1 flag は可否のふるいに使わない。
- 独立な宣言的判断は、元 File の impl 実 ordinal・元 source owner・literal where span・元 binder・子 role owner と、元 method を宣言した親 role の証拠を要求する。元 receiver row の slot はそこで生まれた元 list item slot。child path は [call owner, literal index 0]、入力は同じ一点の捕捉、出力なし。これは **潜在 child の元位置**であって、候補選出済み・子型が解けたことではない。
- 量化子: ある実行器 read : Tape → Option (List Packet) があり、任意の f,q,c に SyntaxScope と実 CallAt があるとき、実 S1 tape の read が成功する。その各 packet の membership と独立な元位置判断は同値。呼出し側は CheckedTable、型付けされた動的 snapshot、候補選出、適合モデル、C561 input や ledger を渡さない。
- 同時非退化例は元 [seed::one].show_pack () 全文、唯一の正 packet がある。第三例 [loop 0].show_pack () も同じ元位置は持ち、変数を recursive RHS や有限型に強制しない。Keep で where 無し、複数 role・同じ head の別候補を drop していないか対照する。固定周に生産器の普遍証明は書かず、固定命題を受け取る正例を適用する。自然な raw ordinal/byte の改ざん対照は、局所 read の検証可能範囲を示すだけ。
- spec §4.5 / §6.3–6.4 の名目引数・where の元構文を保つ。§10.21 の recursive observation はこの境界の結論に含めない。旧 G06 open record tail と C456 の nominal query compilation には直結しない。constructor mode、C561 original author event、K2、候補 mark、packet report はこれ以降の別課題。
