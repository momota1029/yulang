# Raw framing controls (not production syntax)

The independent Python byte oracle first validates UTF-8 strictly. It removes
one required final ASCII LF, splits only on the exact double-LF bytes, rejects
empty/trailing-LF pieces, and places each raw byte range directly. EOF LF
alone gives the empty tape. This does not use any Lean grammar or decoder.

The generated alphabet has ordinary ASCII, LF, CR and 3- and 4-byte Unicode
scalars. Exhausting lengths zero through five and adding fixed initial-byte
and continuation controls produces 4,546 distinct byte strings. Lean checked
the full result (failure, or list of exact spans and bytes): 650 framed,
3,896 rejected, and 650 deliberately wrong tapes rejected by the direct
byte checker. These are not extra real Yulang parser cases.
