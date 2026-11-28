# G06 C499: finite Nat wire for all ordinary where reads

The generic ordinary reading certificates must fit the fixed
`G06FiniteWitness498.localData : List Nat` rather than a new witness type.
Use explicit tags and prefix parsers. The encoded payload carries ordinary
row indices, child logical names and ordered recursively nested records,
and independently replayable lexical bound paths. Decode fails on malformed
or incomplete tags and the public decoder requires no remainder. Prove
the suffix-preserving round trip with token-length fuel, then obtain exactness
between Nat tokens and the existing ordinary where clause judgment. The
finite wire itself may not authorize an authored frame or certify a parent head.
