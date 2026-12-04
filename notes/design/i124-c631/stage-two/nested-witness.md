# C631: the written nested-record witness and isolated repair

The witness really satisfies **all** written premises of
`ScopedTwoOrdinaryStructuralInputsI124` in the frozen frame
`5679f7dce01df5f01c98429d6c2c7419d2c02aa0`. Lean proves these premises in
`nested_file_is_canonical` and `nested_file_has_all_raw_premises`.
There is no reference to an accepted consumer or precomputed report in
the ground or ordinary source witnesses.

The kernel also proves that the nested pattern is lexical, that the
frozen pattern and row readers return none, and that a neighboring flat
record succeeds. In two runtime checks, bytes emitted by the proof
witness exactly equal the original UTF-8 fixture and the unmodified
decoder refuses those exact bytes. This establishes the concrete
forward failure; the single composed kernel statement negating the
whole frozen proposition is separate from these checks.

The isolated first-field separator repair now round-trips **every**
lexical `Pat`, by induction plus a UTF-8 fuel bound. This is the recursive
pattern grammar only, not the whole row or file grammar. The repair
does not replace the frozen implementation. Independent of both the
obstruction and repair, every accepted frozen checker replay recovers
the exact bytes, occurrence and two physical ordinary positions.
Nine focused audit entries add only standard foundational axioms.
