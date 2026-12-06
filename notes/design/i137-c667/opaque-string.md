# Opaque String frame before unescaped interpolation

With a string frame already chosen and no active caller fence, the local recovery scanner takes whole quote runs and consumes a backslash with the next Unicode scalar if present. An unescaped percent yields a stop at that still-unconsumed character; the interpolation continuation is deliberately outside the proved fragment.

Every advance removes input, so the scalar budget cannot be exhausted. The original suffix partitions exactly into consumed and leftover native UTF-8. A wrong-width heredoc run cannot expose phrases that resemble calls between that run and a later genuine close, or before EOF. This proof models the opaque recovery scanner, not syntax's treatment of malformed or Unicode escapes, interpolation, accepting a literal, or ownership in an actual CST. Ten strict additional declaration checks and eight synthetic controls.
