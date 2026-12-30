# Field selection on canonical references

The standard reference type has exactly the field `run` (§4.6).
Ordinary method selection has to consider possible methods before
falling back to a structural record field (§3.2). A reference that
already has its resolved nominal identity cannot acquire additional
fields in that fallback. This is true even when its containing function
is never called:

```yuami
pub read(x:ref _ int)=x.missing
say 3
```

The name `missing` is unknown on this receiver, so the type check must
fail before anything is executed. In contrast, an unconstrained parameter
may acquire a structural field demand:

```yuami
pub read(x)=x.missing
say: read {missing:7,}
```

The first example reaches the ordinary structural field demand with an
exact canonical reference variant on the receiver port. No new name
resolution rule is involved. That demand is visited only after the
ordinary method checks (including receiver conversion candidates);
the reference methods `run`, `get` and `update` are not rejected here.
A locally declared nominal type with the spelling `ref` is a different
variant and retains its own field and method selections.

A named local function or a stored lambda can capture that receiver:

```yuami
pub read(x:ref _ int) = { my local() = x.missing; 3 }
say 3
```

Even when `local` is not called, the declaration must be rejected.
Local generalization uses a separate graph. The capture's resolved
reference owner is therefore retained alongside other known nominal
owners when passing from the enclosing graph into the lifted graph.
The reference has no ordinary structure layout. Unlike a declared
record, it must be represented by the same-center reference annotation
with a fresh content port and a fresh latent row. As with other lifted
captures, use of the closure connects the lifted argument to the
existing outer port. No cell or reference capability is allocated at
this checking step, and no local effect is executed. A structural field
demand on an unannotated capture is still allowed.

The shared regression fixture compares the precise failing source
range, diagnostic cause, public type on success and output across the
ordinary checker, native run, independent CPS and Playground. It
covers named and lambda formals, qualified and renamed type paths,
local aliases, inactive branches, structural projections and the
existing role-selection diagnostic. The captured-reference controls
also distinguish named and lifted lambda declarations, returned
closures, unused closures, lexical names, unannotated captures and
nominal shadows. They preserve exact public types, the result values,
the reference's latent effect and the effects of an independent
callback. Positive renamed-import and qualified-shadow programs are
checked by the ordinary machine and Playground; the experimental CPS
subset does not yet support those forms or the unused captured-get
function.

For §6 of the unified inference design, the related core
`Yulang.RoleAtUse.declared_fields` treats successful selections on
known owners whose declarations remain stable. The reference-center
contracts in `Yulang.ReferenceCenters.identity_iff` and
`Yulang.ReferenceHeads.same_center` remain unchanged. The addition
does not introduce a reference field or a new execution rule.
The lifted reference owner follows the same existing witness and
reference contracts: the outer value's owner is known before the
lift, the new argument has that nominal owner with a single center,
and application reconnects the fresh ports to the actual capture. The
core's positive field-selection theorem does not establish this
specific Rust rejection or its source span; those are checked by
the regressions below, not claimed as a new Lean correspondence.

```sh
cargo test -p yu-core --features syntax,cps-experiment --test reference_member_selection
(cd web/playground && npm run build:wasm)
node notes/verification/reference-member-selection/check-playground.mjs "$PWD"
```
