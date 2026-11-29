# C511 direct sparse C415 replay

The experimental sparse replay now checks four sparse lists directly and then uses the exact actual rows, original ordinal candidate readers, and the prior literal body readers. It never expands the certificate in executable replay: the dense adapter is used solely in a proof of original raw-cycle safety and in the extensional comparison theorem. On every sparse packet, including arbitrary failed or forged input, direct replay is exactly the old result after expansion. On every old packet, compression followed by direct replay gives exactly the old result. A kernel fixture checks successful direct replay of the actual authored example and rejection with the parent ordinal corrupted.

This capability is an alternate verified function, not a change to default checking or the externally accepted packet format. Production still maps from a dense intermediate and this result does not assert bounds on runtime, arithmetic bit width or K2 semantics.
