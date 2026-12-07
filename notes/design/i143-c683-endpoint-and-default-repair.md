# I-143 C683: oriented endpoints and default-before-union

## Separate exact endpoint path

For each captured local value axis, infer the sign of its first occurrence
and then check every occurrence. An arrow domain flips a sign; the other
listed constructors preserve it. An opposite occurrence or a row that
mentions a captured value slot is not silently accepted. No 2^n search is
needed. Free values and checked rows stay fixed.

For a checked expression, orient the local order coordinate by coordinate.
The expression is monotone for this order, including defaults, record
construction, unions, intersections, arrows, products and variants. Its
least and greatest values are attained by substituting the oriented bottom
and top endpoints. The two universal comparisons are exact against any
Common type. A separate clause adapter preserves the whole residual model
set and uses only this weaker, exact universal interface, not a fake
fresh-tag certificate. The old interface remains applied where it works.

The mixed hole-or-Bool-result-arrow payload rejected by the old generic
tag-transfer theorem has exact oriented endpoints in this adapter. The
full authored inputs with genuinely mixed signs used as controls remain
deferred; this endpoint component alone is not reported as an executable
recovery on those inputs.

## A default can repair a union before flattening

If an authored record default is immediately over a union, scan each
original branch separately, apply that exact same default to each,
and then test the resulting effective layouts for compatibility.
The existing masked all-depth theorem justifies distributing the default
over this union. The rewritten view is used only for comparison; neither
the authored subject nor the actual residual contract changes. This allows
a closed branch lacking the target field to keep the actual fallback,
even when the original union could not be represented as a plain flat
record. It does not push defaults through intersections.

The real fixtures exercise an empty closed branch, a shared other field,
and the reverse branch order. The previous entry deferred, the new entry
finds one alternative and removes the residual. With a default on an
unrelated label the optional-only obstruction remains; a finite closed
intersection with different label sets also remains deferred in the real
AST. Check the focused kernel audit before interpreting runtime guards as
verification of all actual outputs.
