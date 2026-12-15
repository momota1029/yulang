# `chasa-recover` parser conventions

These rules apply to `crates/yu-syntax` and its local parser library in `crates/chasa-recover`.

## Parser composition

- For a parser implementing `chasa_recover::ParserOnce`, use the appropriate `map`, `map_mut` or `map_once` combinator instead of wrapping it in a closure just to map its output.
- When a parser function already accepts the current cursor, call it directly.
- Name an input cursor `i`, following the library's idiom.

## Cursor lifetimes

Use the cursor types in `crates/yu-syntax/src/cursor.rs` in function signatures:

- `SyntaxIn<'_, 'source, '_>` for syntax with its recovery state and output.
- `LexIn<'_, 'source, '_, '_>` for lexical parsing. Keep the reborrow and lexical recovery lifetimes distinct.

Name only the lifetimes the signature needs to relate. Use `i.rb()` to reborrow a syntax cursor for a nested parser.

## Grammar design and recovery

Parser behavior, CST/AST ownership, recovery roles, byte ranges, ambient newline ownership, and dispatch promotion are design decisions. Follow the relevant `Authoritative` grammar/addendum and its gate order. Do not infer a new recovery rule locally from one failing fixture.

A parser change that affects grammar, recovery, CST/AST, diagnostics, or public dispatch needs the user's design approval and a fixture that names the contract.
