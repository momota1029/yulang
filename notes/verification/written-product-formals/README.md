# Which product patterns can bind an entire input?

A function parameter must match every input admitted by its declared type,
even when nobody calls the function (§3.4, §3b.5). For example:

```yuami
pub f((0,x):(int,list never)) = 7
say 2
```

The input `(1,[])` has that type but does not match. The checker reports
`RefutableParameter` at `0`, not at the first call. The same rule rejects
`({a:0}:{a:int,b?:never})`: the record `{a:1,}` is a counterexample.
Make `b` required instead and the record has no values, so its field test
has nothing to miss. Likewise `never` as a tuple component is different
from `list never` as a component. The empty list inhabits the latter.

In [§4b.1](../../../spec/04b-arrays.md) and
[§6.5](../../../spec/06-roles.md), the empty literal generalizes its
element type. A standard array or list can therefore be empty at a
well-formed element type even if the element type has no values. Thus
`(1,[])` witnesses a miss for `(0,x):(int,list (never,int))`; it does
not witness a miss for `(0,x):(int,(never,int))`. No change of an
invariant element type is involved.

The ordinary binding check descends into tuples, records and constructor
payloads; a literal can miss even without an annotation, as in
`pub f((0:int,x))=x`. A pattern alternative keeps its own coverage check.
When the ordinary check defers because a written type contains `never`
or a structural alias, a product can still carry a counterexample. A scalar
test in one field must miss a value of that field's type; the other required
components must all admit values. For closed records, look up fields by
label, including fields the pattern omits. Read a record alias's field types
at its declaration, but interpret literals and opened constructor names in
the pattern's scope. In particular, a constructor named `true` is not the
builtin Boolean literal.

The checker follows standard list and array applications, tuples and
closed records under one traversal budget. To supply a tuple or record
value it needs values for the required components. To form a sequence
item type or to omit an optional field it only needs the corresponding
type to be well-formed within this fragment. An unresolved constructor,
an extra argument, or a nominal type shadowing a standard sequence
supplies no empty-sequence witness. In the resolved core, [the nil typing
rule](../../../lean/Yulang/CommonListNil.lean) admits every element type.
It does not prove that a particular Rust source name denotes that
constructor.

The additional check does not infer missing domains, inspect patterns on
optional fields, decide list-pattern coverage, or decide coverage of an
alternative. A spread, a repeated field, overlapping annotations, an
unresolved type, or reaching the bounded traversal limit leaves the original
check in charge. A known list or omitted optional field can witness another
component's failure; neither is itself a failing pattern.

In the resolved kernel, `Yulang.ScopedCasePatterns.TotalTyping.pair` and
`TotalTyping.field` combine total component patterns.
[`TotalTyping.matches`](../../../lean/Yulang/ScopedCaseTotal.lean) proves that
a resolved, total pattern matches every value of its input type. This does
not prove that Rust source resolution corresponds to the kernel.

To check diagnostics, output and source spans in native and WebAssembly modes:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test written_product_formals
(cd web/playground && npm run build:wasm)
node notes/verification/written-product-formals/check-playground.mjs "$PWD"
```

The lexical fixtures compare imported and qualified record aliases with the
constructor opened on either side. A source-accepted inline module may still
be outside the experimental CPS runtime subset; that is not a successful
CPS execution.

The witness examples `(1,[])` and `{a:1,}` describe the specified types,
not successful invocations on the currently supported lowering paths.
The rejection probes include both unused functions and calls with those
values. The accepted controls exercise the dormant annotated binders;
they do not claim that such invocations already work. The deferred
fixture separates the experimental CPS limit for `[]:list never` from
its ordinary frontend result. The separate observation fixture includes
two aliases with fields of type `never`, one required and one optional.
Compare those observations against the unchanged frontend rather than
assuming the alias declarations support either field shape. In particular,
an earlier diagnostic at the declaration does not demonstrate that a
later pattern was accepted or rejected by the inhabitance check.
