# The public option type in a written annotation

The standard prelude declares `pub enum opt 'a = nil | just 'a`. With the
standard library installed, the following program prints `just 7` and
`nil`. The public type of `keep` is `opt int -> opt int`.

```yulang
pub keep(x:std::prelude::opt int):std::prelude::opt int=x
say: keep (just 7)
say: keep nil
```

Sections 2.4, 4.1 and 8.5 give the public type one declaration identity.
Qualifying the annotation does not change its arity, widen its payload or
introduce another enum. The same rule applies inside an alias. A local
type called `opt` does not redirect the explicitly qualified standard
path; conversely, a source module called `std` takes precedence over the
bundled module.

Run the same programs through the CLI and a built Playground:

```sh
python3 notes/verification/prelude-option-type/check.py /path/to/yuami
node notes/verification/prelude-option-type/check-playground.mjs "$PWD"
```

A malformed type application or a mismatched return annotation is rejected
even if the function is never called and the script would otherwise print
a value. The CLI also calls a function from a separate source file.

The CLI compares the full published type and the printed values. Programs
within the experimental CPS subset run in that mode as well. The Wasm
probe additionally checks an edit and its restoration.

For the §6 resolved inference core, the two installed spellings supply
the same nominal owner to the ordinary unary type application; they do
not extend subtyping or kind inference. `GeneralNominalIdentities.source_identity`
expresses injectivity for *resolved* origins, not a proof that the Rust
name resolver picks the correct origin for every source spelling.
