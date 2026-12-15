# Roles

A role gives a name to behavior that differs from type to type.
It is close to a Haskell type class or a Rust trait.
`role` declares the required methods, and `impl` implements them for each type.

::: warning Limits of the preview
In the current implementation, `impl` can target built-in types such as `int` and `bool`,
and an `impl` with extra arguments written inside a `struct`'s `with:` block.
An `impl` that targets a struct you declared yourself, such as `impl Describe point:`, does not work yet.
:::

## Declaring and implementing

```yulang
role Describe 'a:
    our a.describe: str

impl Describe int:
    our n.describe = "the number " + n.show

impl Describe bool:
    our b.describe = if b: "yes" else: "no"

say: 3.describe
say: true.describe
```

```text
the number 3
yes
```

- `role Describe 'a:` declares a role `Describe` over a type `'a`.
- `our a.describe: str` says that a value `a` of type `'a` has a method `.describe` returning a `str`.
- `impl Describe int:` is the implementation for `int`. The `n` inside stands for the value the method is called on.

## Functions that use a role

When a function uses a role's method, its type gets the condition "implements this role".

```yulang
role Describe 'a:
    our a.describe: str

impl Describe int:
    our n.describe = "the number " + n.show

impl Describe bool:
    our b.describe = if b: "yes" else: "no"

pub both x y = x.describe + " / " + y.describe

say: both 1 false
```

```text
the number 1 / no
```

`yulang check --types` gives `both` this type:

```text
both: 'a -> 'b -> str where 'a: Describe, 'b: Describe
```

`x` and `y` may have different types, as long as each implements `Describe`.
Which implementation is used is decided at each call site from the argument types.

The standard operators are defined with roles too.
For example, `+` is `Add`, and anything a `for` loop can iterate is a `Fold`.

```yulang
pub sum xs = xs.fold 0 (\acc x -> acc + x)

say: sum [1, 2, 3]
say: sum [1.5, 2.5]
```

```text
6
4.0
```

```text
sum: 'a -> ('b | int) where 'a: Fold(item = 'b), ('b | int): Add
```

`Fold(item = 'b)` means "a `Fold` whose element type is `'b`".
`('b | int)` joins the element type with the type of the initial value `0`, and the condition asks that addition works on it.

## derives

Common roles are implemented automatically when a `struct` declaration has `derives`.
`Eq` gives comparison with `==`, and `Debug` gives display with `.debug`.

```yulang
struct point { x: int, y: int } derives Eq, Debug

say: point { x: 1, y: 2 } == point { x: 1, y: 2 }
say: (point { x: 1, y: 2 }).debug
```

```text
true
point { x: 1, y: 2 }
```

## Roles with arguments and associated types

A role can take two or more type arguments. Declaring an **associated type** with `type` lets the role use a type that each implementation decides.

An `impl` written inside a `struct`'s `with:` block takes that struct as the role's first argument.

```yulang
role Pick 'container 'key:
    type value
    our container.pick: 'key -> value

struct pair 'left 'right { left: 'left, right: 'right } with:
    impl Pick int:
        type value = 'left
        our p.pick _ = p.left

    impl Pick bool:
        type value = 'right
        our p.pick _ = p.right

my p = pair { left: 10, right: false }

say: (p.pick 0, p.pick true)
```

```text
(10, false)
```

- `role Pick 'container 'key:` takes two arguments: the container type and the key type.
- `type value` is an associated type. What is picked out is decided by each implementation.
- `impl Pick int:` implements `Pick (pair 'left 'right) int`: with an `int` key it picks `left`. `impl Pick bool:` handles a `bool` key and picks `right`.
- `p.pick 0` and `p.pick true` select different implementations by the key type, and their results have the types `int` and `bool`.

## Where to go next

- [Getting started](./): overview and how to try it
- [Values and functions](./values)
- [Effects](./effects)
