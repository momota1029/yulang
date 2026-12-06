#!/usr/bin/env python3
"""Check exact Git blob IDs and the Rust branch order transcribed by C663.

No Rust compilation or parser replay is performed by this script.
"""
import hashlib
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
manifest = Path(__file__).with_name("rust-blobs.txt")
sources = {}
for line in manifest.read_text().splitlines():
    expected, name = line.split("  ", 1)
    data = (root / name).read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != expected:
        raise SystemExit(f"pin mismatch: {name}, {actual}, expected {expected}")
    sources[name] = data.decode("utf-8")
print(f"PINNED {len(sources)} Rust blobs; no Rust binary invoked")

def order(name, start, end, tokens):
    source = sources[name]
    fragment = source.split(start, 1)[1].split(end, 1)[0]
    at = 0
    for s in tokens:
        got = fragment.find(s, at)
        if got < 0:
            raise SystemExit(f"ordered source fragment absent: {name} {s!r}")
        at = got + len(s)
    source_start = source.index(start)
    lines = (source.count("\n", 0, source_start) + 1,
             source.count("\n", 0, source_start + len(start) + len(fragment)) + 1)
    print(f"READ {name}:{lines[0]}-{lines[1]} ordered {len(tokens)} source anchors")

order("lexical/lexer.rs", "fn scan_horizontal_whitespace", "fn scan_newline",
      ["' ' | '\\t'", "while matches!", "Trivia::whitespace"])
order("lexical/item.rs", "fn indentation_after_newline<'a>", "#[derive",
      ["TriviaKind::Newline", "indentation = 0;", "TriviaKind::Whitespace if at_line_start",
       "part.text.chars().count()", "_ => at_line_start = false", "saw_newline.then_some"])
order("lexical/trivia.rs", "fn observe_ordinary_trivia", "fn ordinary_block_comment_suffix",
      ['source.starts_with("/*")', "ordinary_block_comment_suffix", "if !opaque_comments",
       "for character in comment[..consumed].chars()", "raw_trivia_character"])
order("lexical/item.rs", "fn has_line_feed", "pub(crate) enum TriviaKind",
      ["self.kind == TriviaKind::Newline", "self.text.ends_with('\\n')"])
order("expression/operator_chain.rs", "pub(crate) fn tail_normalized", "fn is_with_tail_item",
      ["is_active_stop", "postfix_if_candidate", "nesting.exhausted()",
       "if item.leading_view().is_grammar_empty()", "Some(TokenKind::LParen)",
       "return call_tail_normalized", "Some(TokenKind::Dot)", "return dot_tail_normalized",
       "if is_ml_argument", "return ml_argument"])
order("expression/operator_chain.rs", "fn is_ml_argument", "pub(crate) fn chain_continuation",
      ["!is_nud_item", "is_grammar_empty", "MlMode::None",
       "indentation_after_newline", "indentation > baseline"])
order("expression/operator_chain.rs", "fn ml_argument(", "fn operator_nud",
      ["emit_all_remaining_leading", "start_node(SyntaxKind::MlArgument", "expr_from_nud_normalized",
       "MlMode::None", "finish_node", "continue_normalized_tail", "MlMode::All"])
order("expression/tails/fixed_access.rs", "fn field_tail_normalized", "fn field_item_normalized",
      ["start_node(SyntaxKind::FieldTail", "emit_token_item(&mut i, dot)", "is_fixed_tail_boundary",
       "TokenKind::Identifier | TokenKind::Integer", "is_grammar_empty()",
       "emit_token_item(&mut i, name)", "finish_node", "scan_tail_after_accept_normalized",
       "emit_fixed_tail_missing"])
order("literal/mod.rs", "fn emit_string_escape", "fn emit_unicode_escape",
      ["scan_unicode_start", "emit_unicode_escape", "let at_close", "escaped_quote_before_close",
       'starts_with("\\"\\"")', "if (at_close && !escaped_quote_before_close) || at_eof",
       "emit_literal_missing", "return EscapeExit::Continue", "scan_simple_escape_target"])
order("literal/mod.rs", "fn scan_simple_escape_target", "fn scan_unicode_hex",
      ["target.next()", "character == '\\n'", "starts_with(\"u{\")"])
order("lexical/current_item.rs", "fn scan_current_item", "let Some(trivia) = i.token(scan_trivia_part)",
      ['i.remainder().starts_with("--")', "&& dash_comment(", "i.token(scan_dash_line_comment)"])
order("lexical/expression_item.rs", "let is_doc_marker", "let (current, consumed)",
      ['source.starts_with("--")', '!source.starts_with("---")', "doc_boundary",
       "indentation_after_newline()", "judge_document_marker"])
