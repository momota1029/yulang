# C516 | G06 の ledger frames を G07 の候補一覧に代用できない
C509 の元の concrete ledger は G06 の frames を一つも持たないが、元 selected report と独立な残部・実 where は成立する。その ledger の frames に属することを全ての読取りに要求するどんな reader でも、同じ元報告を旧三列 wire のどれからも受理できない。失敗は実 reader の一候補に対するもので、G07Goal515 全体への反例ではない。s.frames を再利用・書換えればよいという結論でもない。元の producer が供給する G07 の selected frame を別に実装・検証する必要がある。
