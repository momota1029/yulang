# Native UTF-8 document-marker model

The byte judge counts the maximal initial run of ASCII hyphens, then examines only ASCII horizontal spaces/tabs and the required LF/CRLF suffix where selected by the strict character judge. The proofs identify the byte judge with the character judge on every Lean String, also when an already-owned prefix is supplied. Unicode dashes are not ASCII hyphens; fullwidth space is not horizontal ASCII trivia. Prefix ownership itself is supplied, not inferred.

Run `replay-native-doc.sh` to repeat fifteen additional strict declaration checks and six runnable comparisons. This is a proof about explicit Lean models and native UTF-8 encoding, not a run of the Rust tokenizer or parser. It neither chooses nor freezes a language rule.
