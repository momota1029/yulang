# Reference arithmetic argument diagnostics

A reference does not implicitly delegate arithmetic methods to its stored
value (§6.4). A closed-root arithmetic mismatch with a unique authored
application identifies the actual argument, including C-call punctuation or
a colon. The corresponding infix and unrelated failures retain their own
diagnostics; valid reads, nominal member calls and permitted casts are
unchanged.

Build the ordinary CLI from the base and candidate, copy them into a
directory as `base-yulang` and `candidate-yulang`, then run:

```sh
python3 notes/verification/reference-arithmetic-span/check.py /path/to/binaries
node notes/verification/reference-arithmetic-span/check-playground.mjs "$PWD"
```

The CLI probe compares complete unchanged controls and verifies the exact
argument range, including the reviewed §6.4 specification example. The
Playground probe compares a fresh error with the error from an edit after
a non-ASCII prefix and restores the original source. The native regression
also checks linked source locations. This change retains an origin for a
resolved, failed constraint; it does not alter the §6 typing or execution
judgments or establish a new correspondence with Lean.
