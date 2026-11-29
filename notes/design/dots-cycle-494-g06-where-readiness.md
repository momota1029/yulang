# G06: lexical read, constructor availability, and no issuance (cycle 494 C)

既存 `WhereProducer321.Child` の literal variable operand を同じ下/中央/上の論理名への反射的読取りで構成できる。constructor が見えていることは前提にしない。単一引数なので任意 `Supported` の `Ready` はこの lower で一つの tag の `Knows` と同値、`Delayed` はその tag が一つもないことと同値。C493 の安全な原入力では後者が成立し、元候補に where request の形はあっても発行を伴わない。保持済みの実行側 C414 pending と照合する。出力由来の行が実在する場合は、同じ構文と引数でも completion に応じ Ready と Delayed が変わる。独立の provenance なしに available にしない。
