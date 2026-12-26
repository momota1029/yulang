# Modules and visibility

Use `mod` to group related names in a module.
Use `::` to refer to a name inside a module.
Import a name with `use` to avoid repeating its path.

## Group names with `mod` and `::`

Indent declarations one level under `mod name:`.
Mark a declaration `pub` so callers outside the module can refer to it as `name::member`.

```yulang
mod distance:
    my meters_per_km = 1000
    pub meters km = km * meters_per_km

say: distance::meters 3
```

```text
3000
```

The parent module cannot access `distance::meters_per_km`.
A child module can see names that its parent declares with `my`.

## Set visibility with `my`, `our`, and `pub`

A **band** consists of an entry file and the modules it loads through `mod`.
Choose the visibility of each name declared directly in a module.

| Declaration | Where the name is visible |
| --- | --- |
| `my` | In the declaring module and its descendants |
| `our` | Anywhere in the same band |
| `pub` | Inside and outside the band |

For a name to be accessible from another band, every module along the path must also be public.
An `our` or `pub` declaration cannot redefine a [function or value](./functions.md) of the same name in the same module.

```yulang
mod price:
    our tax = 10
    pub total amount = amount + tax

say price::tax
say: price::total 100
```

```text
10
110
```

## Import names with `use` and `as`

`use path::name` brings `name` into scope.
Add `as` to give it a local alias.
List several names from the same module inside `{...}`.

```yulang
use std::int::{add as plus, mul}

say: plus 2 3
say: mul 2 3
say: std::int::add 2 3
```

```text
5
6
5
```

`std::` refers to the standard library.
Ordinary scripts import `std::prelude::*` implicitly, so [`just` and `nil`](./errors.md) are already in scope.

## Select imports with `*` and `without`

`use m::*` imports every name in `m` visible to the caller.
List any names to exclude after `without`.

```yulang
mod units:
    pub hour = 60
    pub day = 24

mod shift:
    pub day = 8

use units::* without day
use shift::*
say: hour * day
say: hour * units::day
```

```text
480
1440
```

Omitting `without day` brings both definitions of `day` into scope.
The ambiguity becomes an error when the code uses `day`.

A local definition takes precedence over a name imported through `*`.
An explicit import such as `use units::day` conflicts with a local definition of the same name and causes an error.
In `use units::{*, day as hours_per_day}`, the wildcard still includes `day`.

## Re-export names with `pub use`

A plain `use` keeps the imported name private to the module.
Use `our use` to re-export it within the band or `pub use` to make it available outside the band as well.
The original declaration runs its initializer only once, even if the re-export uses an alias.

```yulang
mod tools:
    pub use std::int::mul as product

say: tools::product 6 7
```

```text
42
```

## Load a file with `mod helper;`

When `math.yu` declares `mod helper;`, Yulang looks for the child module in four locations.
It loads the file if exactly one exists and reports an ambiguity if more than one exists.

- `helper.yu`
- `helper/mod.yu`
- `math/helper.yu`
- `math/helper/mod.yu`

For a declaration in `mod.yu`, Yulang checks only the first two paths relative to the directory containing `mod.yu`.
`use mod helper::answer` is shorthand for `mod helper;` followed by `use helper::answer`.

A **realm** is a unit of distribution that can contain several bands.
Use a path such as `use realm/tools/helper::answer` to import a public name from another band in the same realm.
Starting at the entry file's directory, Yulang searches upward for the first directory containing `realm.toml`.
It looks for `tools/helper.yu` relative to that directory.
If it finds no `realm.toml`, it uses the entry file's directory.
