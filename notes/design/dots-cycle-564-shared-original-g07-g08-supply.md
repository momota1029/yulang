# C564 / I-109 段4: 元 G07/G08 の共通供給

固定本文は C563 の `OriginalG07G08SupplyGoal563`。先に設計した手順を、旧命題・旧 checker を変更せず実装する。

## G07: 一報告に一つ、すべての報告に共通の欄

任意の元問題 `p`、ledger `s` に対し一つの `SeparateChosenInputs517 p`。報告のデータだけ、すなわち残余キー、lower/upper の形、where 使用キー、元の result tree/判定/書込みを完全に保持する自然数コードを構成した。全ての `Nat → Capture` や選択木の証拠を数えるのではない。報告のフィールドが異なるとコードが異なることは Lean で証明した。exact 報告ごとに、有限観測を復元した元アンカーを一つ選び、その preorder の位置と報告コードの組を一つの読み取り位置へ送る。両欄は同一の **完全な元 request** のときだけ開く。元宣言の ordinal を作り直さず、読み取り用の位置と区別する。元の postwrite epoch は C517 の接続のまま。

これは古典的選択による可算索引つきの存在証明。有限表、実行可能なグローバル判定、報告前に全証拠を列挙する実装ではない。proof term が無限になり得る C516 の例とも両立する。

## G08: 報告・frame より前の有限列挙

任意の元問題 `p`、ledger `s` に対し一つのリストを、元の visible/raw ordinal、実引数と literal head、元の origin、普通の centre と独立に公開された lower/upper の実方程式、既存の nominal observations から作る。plain では元の tag の tree と左右の括りを保持する。nominal は既承認の同名 unary の二枝を読み、実 lower/centre/upper payload を保持する。余分な候補は既存の `checkFinitePlain521` / `checkFiniteNominal521` で落とし、出所なしの候補を有効としない。重複除去、サイズ最適化、候補選出はこの段では主張しない。

既に独立に与えられた exact frame と ordered tape の各報告には、同じ元の位置の正しい wire がこのリストから取れる。where code は旧 literal 証明から報告ごとに取る。報告時に再取得するのは wires と code だけで、catalogue ではない。既存 checker に同じ body と literal where/B6 の書込みを渡す。I-103 の抑止を変更せず、I-108 が禁止する架空の区間や ambient の探索は追加しない。
