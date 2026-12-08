# I-144 C690: first general symbolic composition rules

The frozen actual entry is not complete for the fixed F: even a
typeable fixed-family literal or a pair of two supported symbolic
computations is deferred. The first gap is not a special handler
shape. An implementation needs recursion through constructors.

Add a single compositional family elaboration component. It computes
a symbolic internal type/row term from the original resolved AST and
the unchanged declaration table, before any valuation. The semantics
are independent Typing in that declaration environment. Use C689 as
one allowed operation component when it actually emits a template.
The general constructors are literal, empty record, product, variant
and a conditional with a literal Boolean guard. No guard holds an
inferred answer; declaration references and the same valuation flow
through both children. If a case is not checked, return no symbolic
program; the outer residual remains necessary.

For every declaration table, source, valuation and expected output,
every returned plan denotes a single principal scheme for that source
in the current common model. In particular products are valid for
all interpreted types and arbitrary rows, not just the two witnessed
heads. The coverage obligation “every member of F gets a plan” remains
separate and is not inferred from this guarantee. This internal code
changes no written type syntax, Rust, or public display format.
