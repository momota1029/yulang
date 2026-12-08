# C701 continuation: common-mask callback trees

The existing structural emitter already collects call sites and subtracts a
common named mask. Prove the other direction from independent Typing for
arbitrary binary products of callback leaves of the form
`catch f(): op(...), _ -> scalar; v -> v`. The leaves may have different
result variables or constants; for this proof their resolved declarations
must share the same handled operation identity. Do not infer a common
identity from equal ground types.

Invert each ordinary application and handler. The body records one call
computation per leaf; the result has the matched value shape and the join
of individual residual rows. Choose that join as the shared tail. Every
actual call/fetch row is below named head plus that tail; weaken each
required latent row to that bound and intersect the resulting arrows.
Conversely an arbitrary instantiation of the one public common-tail type
supplies all the leaf arrow requirements and bounds each residual row.
Compare both directions with the actual structural port compiler and
checked readback. The original distinct-mask limitation is not changed.
