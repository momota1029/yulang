# Both public names of the standard result type

The standard prelude declares `result 'ok 'err`. Writing the module path
in a type annotation does not introduce a new enum. For example:

```yulang
pub keep(x:std::data::result::result int str):std::prelude::result int str=x
say: keep (result::ok 7)
say: keep (result::err "sad")
```

The success payload must be an integer and the failure payload a string;
the same requirements apply to the parameter and the return value. In
particular, permission to return an integer on success does not let a
function return an integer as an error. For `E::wrap`, the error family
is `E` even on a successful return.

Sections 2.4, 4.2 and 8 specify re-exports, applications of nominal types
and the standard result declaration. Both paths refer to the installed
declaration, not a local type named `result`. Conversely, a local module
named `std` is looked up normally and does not inherit missing names from
the standard library.

Run the same checks using a built CLI or the built Playground:

```sh
node notes/verification/qualified-result-type/check.mjs cli /path/to/yuami
node notes/verification/qualified-result-type/check.mjs playground "$PWD"
```

The checks compare the two qualified spellings with the unqualified
declaration at call, return and storage boundaries. They also exercise
module scoping, kind and arity errors, and a successful wrap with an
incorrectly claimed error family. The CLI checks a separately loaded
module; the Playground changes a valid payload to an invalid one and
restores it in the same session. The native tests additionally distinguish
a custom prelude from the installed standard prelude.

In the §6 resolved core, both spellings supply the same nominal identity
and the same two argument positions. `GeneralNominalIdentities.source_identity`
states injectivity of the encoding of resolved origins. It does not prove
the source-path lookup implemented in Rust, the correspondence for
handler-generated tags, or a new subtyping or effect rule. This change
does not introduce module-path aliases for constructors or generalize
the supported effect-operation signatures.
