# C516 / I-104 2周目 | 固定した G07 goal の実行境界
元の三個の Nat 列 G07Wire508 を変えず、現行 raw/values と prewrite selected proposal を一つの実行可能 envelope に合成する。selected は元の実在 event の読み取り、元の root guard、source 由来の local receipts、元の literal write の照合が成立してから受理し、意味だけ C515 が固定した postwrite epoch に送る。旧 flat と mixed tag 拒否は厳密保存。G07Goal515 自体、SourceSupply507、旧 G07 は変更しない。

任意の p・ledger・独立 reader について、selected の witness 存在はその同じ元報告を表す木が reader でアドレス可能であることと同値。独立原報告全般の意味の側は全 raw/value/selected で示す。reader が全元報告に対して少なくとも一つの正確な木を供給する条件を別に特定し、満たしていないのに G07 全体を主張しない。性能の実験なし。
