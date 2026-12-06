# Exact local line-document extent from native bytes

For the selected two-hyphen line form, the accepted character judgment forces an actual ASCII prefix of length two. Removing those two bytes from native UTF-8 is therefore exactly encoding after dropping the two characters. The native model independently selects the marker, cuts the byte prefix, and computes the first LF/CRLF offset or the width at EOF. It agrees with the complete modeled line range, including the empty end marker, for every Lean String at the modeled line-start position.

The first six controls are synthetic. Another six are extracted from `public_line_doc_matrix_has_exact_direct_topology` in the exact existing Rust blob `2d73ace8564a3acb84832300ad3629a7b44e8765`, `crates/yu-syntax/src/tests/doc_comment_matrix.rs` in reference `5000431825d0f1bb0aac32d4f765054f8a57eaa2`. These are actual checked-in inputs, not comparator results: the test's Rust assertions and parser were not executed here. The replay takes the pinned `crates/yu-syntax/src` tree as its second argument.

This proves a local extent in the selected line form, not owner selection throughout declarations, inline topology, block matching, or Rust execution.
