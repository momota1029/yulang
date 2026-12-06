# Native block-close judgment

The scope is the single-candidate sink-free judge in exact `yumark/judge.rs` blob `9229677fd4d73c69e1638edb4d623a4ae700baf2`. A close needs an active block after its opening line, a physical line start, and the base column. The strict suffix is ASCII horizontal trivia followed by LF, CRLF, or EOF. This EOF permission differs from a strict opening marker. Empty input after the opening line gives a zero-width missing delimiter, not a committed termination chunk.

The local byte and character judgments agree for every native Lean String. A close commits precisely the three marker bytes and not its suffix. Eleven synthetic controls and a separately extracted existing source input check these distinctions. The latter is from the pinned `doc_comment_matrix.rs`, where the original Rust test asserts the suffix remains outside the doc. We checked the local model on that exact source, not the Rust assertion, production dispatch, or whole-document topology.
