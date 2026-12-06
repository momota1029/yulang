# I-137: native acquisition only when it can affect the answer

For the archived implementation, evaluation first yields one exact outcome from the fixed C650 static/normal machinery. A source occurrence check may then remove a static outcome, but cannot manufacture a result or alter a resolved result. This packet asks a narrower question for checking a submitted result: when could varying the occurrence boolean actually change the answer?

The answer is precisely when the submitted result equals the exact static diagnostic result prior to that guard. A different result, including missing, re-ordered, or repeated faults, is already denied. A true absence of a static result is also independent of native acquisition. The proof uses the exact original C650/C651 executable entry and original normal backend as previously rebuilt in C671. Unknown in the one sensitive case is retained distinctly. No new Lean claim about Rust completeness or syntax semantics.
