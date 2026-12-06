# Byte extent of Unicode escape-owned events

For arbitrary Lean String input, the ASCII hexadecimal prefix on native bytes equals encoding the scalar prefix. Neither Unicode lookalikes nor a byte within their encoding can be mistaken for ASCII hex. The local escape partitions native UTF-8 into hex, malformed payload, consumed brace if any, and exact leftover caller bytes. A nonempty malformed payload has strictly positive byte width, including a multibyte scalar. An immediate brace takes one byte and separately needs a preceding zero-width hex Missing; at immediate EOF, missing hex and missing brace are two distinct slots even when both offsets agree.

The eight runtime cases include raw bytes and caller boundaries; all concern local escaped content, not outer StringLiteral's own Missing child or parser execution. Nine additional declaration checks, standard axioms only.
