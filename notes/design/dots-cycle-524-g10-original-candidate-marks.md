# C524 / G10: 実候補の三値と二つの ordinal

参照: C443 G10, spec 6.2, 6.3, I-103/I-106。X6 の旧 Yulang2 実機観測は構造 variant head の parser/lowering 非対応であり、今回の過負荷判定の実機一致を意味しない。

- データ: 呼出位置の元の可視候補列、各可視位置と authored registry の物理位置。各席に元宣言 ID を保持する。後ろの候補の位置は、別 role の行を飛ばしても物理位置のまま。
- 判断: C522 の実入力証拠を保持する match（native/plain または grouped）、肯定的な miss（native rigid または I-103 の guarded）、証拠つき defer。候補未読／検査失敗はどの判断でもなく、空欄を miss や defer で埋めない。
- 入口: 元の可視リスト全体を読み、順序・物理位置・判断を比較する。既存の根 K2 と独立な全候補 signed K2 が選出に先行する。候補の出力がほしいというだけでは match/mismatch を与えない。
- 固定予定 G10Goal: 固定した SourceSupply522 の下で、任意の元問題・ledger・有限実候補 reader に対し、(1) 独立な元の席ごとの読み取り判断と完全な三値 report が checker で両方向に反映され、(2) 唯一の元の席の候補選出は全席を含む正確な安全 gate・根安全・defer なし・唯一の実 match のときに限る。一般ソース producer・where/body の書込み・診断の最終化まで含む命題ではない。複数の物理的 match から勝者を選出しない局所入口であり、duplicate import の言語意味を変更しない。
- 試験: 実の一つの勝者と少なくとも二つの肯定的な miss（名称違いの近似で済ませない）、候補列の途中の hole、同じ位置の実 defer、見かけ位置を raw ordinal に置換した report。
