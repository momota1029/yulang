# I-137 C664: check the LF seam in the whole original tape

C663's prefix model checked the file prefix before asking for terminal
syntax and physical windows. A split lexical check is not automatically
the same as a whole-source check: an appended star can turn a slash
at the end of a truncated prefix into the beginning of a block
comment. This packet proves exactly why the intended LF cut is safe.

- The chosen C663 scanner observes at most two lookahead characters
  for guard markers, none of which can turn the final LF into part of
  a compound opener. For every starting state and suffix, a scoped
  traversal of the concatenation factors uniquely at an empty or
  LF-ended original prefix. At an admitted root prefix both starting
  states for the suffix are the same. Test a one-scalar unsafe cut too.
- Bind the result to the actual bytes: any guarded prediction has the
  full original file and same witnessed terminal slices, including
  the final LF. The entire original scanner and isolated terminal
  scanner produce precisely the same final state, including rejection.
  This describes the existing scoped model, not a complete parser.
- Equal authored terminal line bytes retain the same single computed
  owner tape and the same *relative* three windows under independently
  read path/ordinal/prefix. In the exact archived UTF-8 variant, adding
  one earlier scalar adds three to every absolute window. An extra
  ASCII space *inside* the terminal shape instead changes the relative
  coordinates. A synthetic observation of the old absolute spans
  does not pass on the relocated source, even with anchor replaced.
- The ordinary slash-comment body stops before either CR/LF and
  leaves exact remaining bytes. Its Lean state either remains opaque
  at EOF or resumes with the previous stack after the first break.
  Here a newline is a lexical transition, not a claim that a bare CR
  means a Rust physical LF or changes the Item's indent.
- In the ASCII slice of Rust identifier scanning, after a maximal
  body the lexer takes at most one immediately contiguous question
  mark or bang. It gives the full spelling, not its reserved prefix,
  to later classification; a horizontal gap prevents attachment.
  This is not a Unicode XID port, nor an acceptance claim for the
  whole source example if?!.

Pinned integration 5000431825d0f1bb0aac32d4f765054f8a57eaa2.
Source references: [line trivia lexer](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L669-L704),
[ASCII word within actual XID reader](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/lexical/lexer.rs#L1079-L1122),
and [separate field admission and NUD matching](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/expression/tails/fixed_access.rs#L119-L146).
No actual compiled Rust comparison was added, and no final I-137
proposition has been selected. Run with the focused C663 core output:

    bash notes/design/i137-c664/replay.sh CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C663_CORE_OUTPUT EMPTY_OUTPUT
