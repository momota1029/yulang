# Pinned real-parser follow-up, not yet executed

This is a pre-freeze probe for a Cargo-equipped supervisor. It never
takes a language decision; exploratory outcomes are printed, not guessed.
Run from a clean worktree containing these note files:

```sh
bash notes/design/i137-c662/parser-comparator/run.sh \
  /absolute/path/to/integration-50004318 \
  "$PWD/notes/design/i137-c661/fixtures" \
  /absolute/path/to/new-empty-output
```

Requirements: Rust with edition 2024, Cargo, Python 3.11+ for tomllib, Git,
and already available exact registry dependencies. It aborts on wrong
checkout, dirty parser sources, altered fixtures, a registry choice not
in the committed lock, or missing tools. It writes only to the supplied
fresh output. It does not pull, publish, run a workflow or change Rust.

Specifically, C661's draft used an Option-returning early branch in an
`Iterator::any` predicate; this replacement walks direct header tokens,
selects a unique parse-owned root binding before testing its shape,
and retains the parser's direct-root ordinal for recovery attribution.
Do not treat the reader's premise (an original raw byte range) or Lean's
lexical-block ordinal as the parser's occurrence identity.

All local runs in C662 were Lean, independent fixture-byte checks, shell
syntax validation and a pinned Rust source review. New Rust observations
remain absent unless the above command finishes on an authorized
environment. Eight prior results were obtained with C651's weaker
existential fixture predicate, not this direct-owner test.
