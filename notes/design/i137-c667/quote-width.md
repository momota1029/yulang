# Maximal ASCII quote run under native UTF-8

For every Lean String the maximum ASCII quote run counted on native UTF-8 equals the character count. A one- or two-quote run offers the normal one-quote opener, and three or more offer a maximal heredoc opener. A normal close consumes only one quote; a heredoc requires the entire input run to match the original width. A shorter or longer run is not partially accepted as a close (and the modeled opaque recovery consumes that whole wrong-width run).

Exact Rust source refs: `literal/mod.rs` f7d4229330978a365bd67c4ed07a35cf8f4b2e75 and `lexical/opaque_region.rs` b925ab22a3e5882edb258af9eefc6e974d0d4025 at integration 5000431825d0f1bb0aac32d4f765054f8a57eaa2. This is a local quote-width proof, not the parser's opener selection, string escapes, interpolation, CST, or execution. Eight additional strict declaration outputs and eight model controls.
