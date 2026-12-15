# Effects

Yulang's control mechanisms are built on algebraic effects.
`act` declares **operations**, and code that uses an operation calls it like an ordinary function.
What the operation does is decided by an enclosing `catch`.

## Declaring and receiving an operation

```yulang
act console:
    our read: () -> int

our ask() = console::read()

our run_console(action: [console] _) = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

say: run_console:
    ask() + 1
```

```text
43
```

Step by step:

- `act console:` declares an effect named `console` and puts the operation `read` in it. `read` takes no argument and returns an `int`.
- `ask` just calls `console::read()`. At this point, nothing says what `read` returns.
- In `run_console`, `catch action:` receives the operations raised while `action` is evaluated.
  - The arm `console::read(), k -> ...` is taken when `read` is called. `k` is the **continuation**: a function standing for "the rest of the computation after the call to `read`". `k 42` runs that rest as if `read` had returned `42`.
  - The rest may call `read` again, so the result of `k 42` is wrapped in `run_console` once more.
  - The arm `v -> v` is taken when `action` returns a value without raising an operation.
- The annotation `[console] _` on the argument means "a computation that may raise `console` operations". The `_` leaves the value type to inference.

## How many times to resume

A handler may call the continuation `k` as many times as it likes. If it never calls `k`, the computation stops there. If it calls `k` twice, the rest runs twice from the same point.

In the next example, each call to `coin` resumes with both `true` and `false`, and all results are collected.

```yulang
act flip:
    our coin: () -> bool

our all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]

say: all_paths:
    my a = if flip::coin(): 1 else: 0
    my b = if flip::coin(): 10 else: 0
    my c = if flip::coin(): 100 else: 0
    a + b + c
```

```text
[111, 11, 101, 1, 110, 10, 100, 0]
```

Each of the three `coin` calls splits in two, so eight results appear.

A handler can also carry its own state when it resumes.
The `listen` handler below collects the strings sent with `out::say` and returns them together with the result of the computation.

```yulang
pub act out:
    pub say: str -> ()

our add_and_say() =
    my a = 1 + 2
    out::say a.show
    my b = a + 3
    out::say b.show
    a + b

our listen(x: [_] _, log: str): (_, str) = catch x:
    out::say o, k -> listen(k (), log + "<" + o + ">")
    v -> (v, log)

my (value, log) = listen add_and_say() ""
say value
say log
```

```text
9
<3><6>
```

## Effects in types

Which operations a function may raise shows up in its type.
`yulang check --types` prints the types of `pub` bindings.

```yulang
act console:
    our read: () -> int

pub ask() = console::read()
pub twice() = ask() + ask()

pub run_console(action: [console] _) = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

pub answer = run_console: twice()
say answer
```

```text
84
```

The types in this example are:

```text
ask: () -> [console] int
twice: () -> [console] int
run_console: 'a [console, 'r] -> ['r] 'a
answer: int
```

The `[console]` in the types of `ask` and `twice` says that calling them may raise `console` operations.
The type of `run_console`, `'a [console, 'r] -> ['r] 'a`, reads as "takes a computation that may raise `console` and some other effects `'r`, and leaves only `'r`".
Because `console` is removed, it does not appear in the type of `answer`.

Writing a named type variable instead of `_` states in the annotation that the computation's value and the result have the same type.

```yulang
act console:
    our read: () -> int

pub run_console(action: [console] 'a): 'a = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

pub answer = run_console: console::read() + 1
say answer
```

```text
43
```

The type is the same `'a [console, 'r] -> ['r] 'a` as with `_`.

## Nondeterminism

The standard library provides a nondeterminism effect built on the same idea as `flip` above.
`each` chooses one value from a list or a range, and `guard` discards choices that fail a condition.
`.list` collects the results of every choice, and `.once` returns only the first one, wrapped in `opt`.

```yulang
say: (each [1, 2, 3] + each [10, 20]).list

say: {
    my x = each 1..
    guard: x * x > 50
    x
} .once
```

```text
[11, 21, 12, 22, 13, 23]
just 8
```

`1..` is an unbounded range, but `.once` stops searching as soon as it finds one result, so the program terminates.

## Errors

`error` declares a kind of error. Errors also flow as effects, and `catch` catches them by name.

```yulang
error fs_err:
    not_found str
    denied str

my read path = if path == "/secret":
    fail (fs_err::denied path)
else:
    if path == "/missing":
        fail (fs_err::not_found path)
    else:
        "contents of " + path

my read_or_label path = catch read path:
    fs_err::not_found p, _ -> "(missing " + p + ")"
    fs_err::denied p, _ -> "(denied " + p + ")"
    v -> v

say: read_or_label "/notes"
say: read_or_label "/missing"
say: read_or_label "/secret"
```

```text
contents of /notes
(missing /missing)
(denied /secret)
```

`fail` takes an error value and sends it out as an effect.
The error arms do not call the continuation, so the computation ends where the error was raised.

`E::wrap` closes an error effect into a `result` value.

```yulang
error fs_err:
    not_found str

my read path = if path == "/missing": fail (fs_err::not_found path) else: "ok"

my describe path = case (fs_err::wrap: read path):
    result::ok text -> "read: " + text
    result::err e -> "failed: " + e.show

say: describe "/notes"
say: describe "/missing"
```

```text
read: ok
failed: not_found "/missing"
```

## Other mechanisms are effects too

The `return` and mutable bindings from [Values and functions](./values) sit on the same mechanism.
`sub:` is a handler that receives the `return` operation, and `my $x` installs a handler for the `var` operations.
There is no difference between the handlers you write and the control mechanisms of the standard library.

## Where to go next

- [Roles](./roles): declaring and implementing behavior per type
