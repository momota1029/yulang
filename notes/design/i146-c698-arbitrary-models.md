# Callback comparison beyond the fixed-unit row slice

The resolved Core example does not carry a surface annotation type on
the ordinary lambda binder; it carries the resolved handler permission
and declaration. Do not identify the row-slice theorem with a full
elaboration proof. On this existing Core AST, invert application then
handler then lambda, for any Common computation(s) and family centres.

A call with fixed argument computation x may use f precisely when
there is a result a with f.value <= arrow x a. Its smallest immediate
row is f.row ∪ a.row. The handler's return/operation arms can be read
from that same action. In the archived Core case they give a.value
and unit, with empty immediate rows. Thus its intermediate model is
  ∃ f,a, f.value <= arrow pureUnit a
         ∧ an ordinary target above
           arrow f (union a.value unit, residual [k] (f.row ∪ a.row)).

For any model choose shared tail e = residual [k] (f.row ∪ a.row).
Widen both contravariant input rows (the function value's immediate
row and its call result row) to captureHead[k] ∪ e, and use e in the
overall positive output. The two input mentions can be tied to the
same e without losing any model. Conversely the widened function
argument itself is a valid source witness and its handled residual
is at most e, including for arbitrary nonzero and wrong-key rows.

This yields a checked structural-code comparison for *all* results of
the archived deferred/resumed Core program, whereas the stated
surface annotation has pure, unit-to-unit callback ports. The two
must be reported separately. The code constructor is algebraic,
not a callback AST matcher or a claim of automatic whole-pipeline solving.
