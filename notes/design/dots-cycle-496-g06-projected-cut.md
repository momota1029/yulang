# G06: supported lower の負の証拠と raw K2 の分離

C494 の行なし条件を置き換えず、別の局所入口を作る。原始入力／候補／where は実の C494 locator を使う。コンパイラ側から独立に渡される Table に対し、同じ ordinary state の supported projection 上で lower を分類する。raw K2 は未完の行も含む元の graph で別々に検査する。未完 output 行は型等式として fitting model を制約し得るが、lower の使用根拠にはならない。

最初に有限の cut の checker を定義する。正規化 bounds 上の単調 rank と別のラベル領域 index を置き、mutual bounds で同じ rank になる場合にだけ union 側を強制する。実 usable alias atom には rank の一致でなく cut の一致を要求する。投影先の lower と同じ cut に constructor 行がなければ、任意 Alias proof でそこに届かない。反映は提示した cut に対しての exactness であり、未発見を保留と扱わない。調べる候補の lexical where は登録済み ordinal/位置/ID と原三位置を保つ。入力の check は選出や emit に直結させない。

残り: support の有限全探索を伴わない checker の完備範囲を区別し、表から消えた可視 row と無関係な release の感度を調べる。複数候補の全報告や G04Entry を仮定なしに与える目標ではない。
