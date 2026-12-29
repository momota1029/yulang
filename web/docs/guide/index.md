# Getting started

Yuami is a functional language in which control mechanisms are written as libraries.
Early return, nondeterministic search, mutable bindings, and raising errors all sit on one mechanism: algebraic effects.
Types are inferred, so annotations are rarely needed.

::: warning Preview
This is a preview of Yuami 0.2.0. The implementation is being rebuilt, and parts of the language do not work yet.
Every example in this guide was run on the current implementation, and its output was checked.
:::

```yuami
say: if all [1, 2, 3] < any [4, 5, 6]:
    "found a pair"
else:
    "nothing"
```

```text
found a pair
```

This `if` compares each element of the left list with every element of the right list.
There is no loop and no helper function. `all` and `any` are ordinary values, and the comparison operator lifts over them.

The same mechanism expresses nondeterministic search.

```yuami
say: {
    my a = each 1..
    my b = each a<..
    my c = each b<..
    guard: a * a + b * b == c * c
    (a, b, c)
} .once
```

```text
just (3, 4, 5)
```

The three `each` calls each choose a value, and `guard` discards the choices that fail the condition.
`.once` returns the first result found, wrapped in `opt`.
The code reads straight from top to bottom, while branching and backtracking run underneath.

## Trying it out

The easiest way is the <a href="/" target="_self">Playground</a>, which runs the implementation in your browser.

To run it locally, install the `yuami` command.

```sh
curl -fsSL https://yulang.momota.pw/install.sh | sh
```

On Windows, run this in PowerShell.

```powershell
irm https://yulang.momota.pw/install.ps1 | iex
```

The installer adds `~/.yuami/bin` to `PATH`. If you already have `~/.yulang`, it uses `~/.yulang/bin`.
To build it from source instead, get the repository and run
`cargo build --release --locked -p yu-core --features syntax --bin yuami` (you need a Rust toolchain).

`yuami` runs files and reports types.

```sh
yuami run hello.yu            # run a program
yuami check --types hello.yu  # type-check and print the types of public bindings
yuami test hello.yu           # run tests
```

## A first program

`say` prints a value on one line.

```yuami
say "Hello, World"
say: 1 + 2
```

```text
Hello, World
3
```

The `:` in `say: 1 + 2` passes everything on its right as the argument. It means the same as `say (1 + 2)`.

## Bindings and visibility

`my` gives a name to a value. Listing arguments on the left-hand side makes a function.

```yuami
my double x = x + x
my add x y = x + y
say: double 21
say: add 1 2
```

```text
42
3
```

The keyword before a binding decides where its name is visible.

- `my` — only inside the current scope
- `our` — inside the enclosing module
- `pub` — exported out of the module

For `pub` bindings, `yuami check --types` prints the inferred type.
For example, `pub double x = x + x` gets this type:

```text
double: 'a -> 'a where 'a: Add
```

`'a` is a type variable, and `where 'a: Add` is the condition "`'a` is a type that supports addition".
`double` works on integers and on floats alike.

## Where to go next

- [Values and functions](./values): data shapes, patterns, functions, mutable bindings
- [Effects](./effects): `act` and `catch`, nondeterminism, errors
- [Roles](./roles): declaring and implementing behavior per type
