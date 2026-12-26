# Command line

Use `yulang run` to run a program, `yulang check` to inspect types, and `yulang test` to run tests.
The examples assume that `yulang` is installed and that the current directory contains the source files.
The shell commands use `sh` quoting and `printf`.

## Run a file or a short expression with `run`

Save this program as `main.yu` and run it with `yulang run main.yu` or the shorter `yulang main.yu`.
The call to `say` prints the result on one line.

```yulang
my base = 3
our label = "hello"
pub twice(n: int) = n + n
say: twice base
```

```text
6
```

To run code without creating a file, pass the source as a single argument after `-e`.
To read from standard input, use `-` in place of the file name.
Both commands print `42`.

```sh
yulang run -e 'say: 40 + 2'
printf '%s\n' 'say: 40 + 2' | yulang run -
```

## Choose a command for a PDF, game, WAV file, or video

Choose a command that matches the function in the program.
For instance, giving an article a filename ending in `.mp4` does not turn it into a video.

| Task | Example command | Function and requirements |
| --- | --- | --- |
| Typeset an article | `yulang run -o paper.pdf paper.yu` | [`write_article` and fonts](./documents.md) |
| Open a game window | `yulang run game.yu` | [`game` and the `window` feature](./games.md) |
| Export a performance | `yulang wav song.yu -o song.wav` | [`write_audio` and `conduct`](./music.md) |
| Listen while editing | `yulang play song.yu --watch` | [The `playback` feature](./music.md) |
| Render a video | `yulang movie film.yu -o film.mp4` | [`write_movie` and the video tools](./video.md) |

## Try expressions with `repl` and inspect types with `:type`

Run `yulang repl` in a terminal to start an interactive session (REPL).
Enter only the text after each `yu>` prompt.

```text
yu> my total n = n * 10
yu> total 12
120
yu> :type total 12
int
yu> :quit
```

The definition of `total` remains available on later lines.
The `:type` command shows the type of an expression without running it.

| Input | Action |
| --- | --- |
| `:{` and `:}` | Put each command on its own line to submit the lines between them as a single block. |
| `:cancel` | Discard the block in progress. |
| `:reset` | Clear previous definitions and the output history. |
| `:help`, `:quit` | List commands or end the session, respectively. |

In this preview, the REPL reruns the program from the start, including earlier definitions, and shows only new output.
It discards entries that fail.
The REPL uses the same runtime as the Playground, so use `yulang run` for the [example that reads a file](./library.md).

## Show expression values with `--print-roots`

By default, `run` evaluates expressions without printing their values.
Add `--print-roots` to see the values of top-level expressions after the program’s own output.

```sh
yulang run --print-roots -e '40 + 2'
```

```text
run roots [42]
```

With `say: 40 + 2`, the program prints `42` and the command then prints `run roots [()]`.
The return value of `say` is `()`.

## Inspect public types with `check --types` and `--types-full`

`yulang check main.yu` checks the program without running it.
Place `--types` before the file name to see the types.
If `main.yu` defines `our label = "hello"` and `pub twice(n: int) = n + n`, the command prints two lines.

```sh
yulang check --types main.yu
```

```text
label: str
twice: int -> int
```

The output lists names declared with [`our` and `pub`](./modules.md).
It omits `base` because the program defines it with `my`.
The [type](./types.md) of `twice` describes a function that takes an integer and returns an integer.
If a long type contains `...`, use `--types-full` to see the full type.

```sh
yulang check --types-full main.yu
```

## Pass script arguments after `--`

In `yulang run file -- arguments`, `args::get()` returns the arguments in order as a `list str`.
Save this example as `args.yu`.
With no arguments, `args::get()` returns an empty list.

```yulang
say: args::get()
```

```text
[]
```

Quote a string that contains spaces to pass it as one argument.
The script also receives `--verbose` as written because it follows `--`.

```sh
yulang run args.yu -- "red apple" --verbose
```

```text
[red apple, --verbose]
```

## Run tests in `mod test`

Each value definition in `mod test name:` defines one test.
A function with parameters on the left of `=` serves as a helper.
Use `expected assert_eq expression` to compare the result of the expression with the expected value.

Save this example as `prices.yu`.
The command `yulang run prices.yu` skips the tests and prints the result of `price 3`.

```yulang
my price count = count * 120
say: price 3

mod test prices:
    my cost n = price n
    my empty = 0 assert_eq cost 0
    my pair = 240 assert_eq cost 2
```

```text
360
```

The command `yulang test prices.yu` runs two tests, `empty` and `pair`.

```sh
yulang test prices.yu
```

```text
test result: 2 passed; 0 failed
```

Changing the expected value in `pair` to 200 produces `FAIL prices::pair` and `200 != 240` on standard error.
The remaining tests still run after a failure.
If any test fails, the command exits with status 1.

## Troubleshoot diagnostics

If `run` reports a type error, use `yulang check` on the same file.
This lets you inspect the reported location without repeating output or file writes.

| Message or symptom | What to check |
| --- | --- |
| `usage: yulang` | Give `run` only one input (a file, standard input, or `-e`). Put `--` before the script arguments. |
| `Unknown("twice")` | Check the spelling of `twice` and the [names imported with `use`](./modules.md). |
| `NonExhaustiveCase` | Check that the [`case` branches](./types.md) without `if` cover every possible input. |
| `ModuleLoad(Conflict(...))` | Look for more than one candidate with the same name in the [child module search paths](./modules.md). |
| `check` succeeds but a test fails | `check` skips `mod test`. Use `test` to find the failing test and check its expected value. |
