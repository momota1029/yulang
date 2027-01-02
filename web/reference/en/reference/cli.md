# Command line

Use `yuami run` to run a program, `yuami check` to inspect types, and `yuami test` to run tests.
The examples assume that `yuami` is installed and that the current directory contains the source files.
The shell commands use `sh` quoting and `printf`.

## Run a file or a short expression with `run`

Save this program as `main.yu` and run it with `yuami run main.yu` or the shorter `yuami main.yu`.
The call to `say` prints the result on one line.

```yuami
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
yuami run -e 'say: 40 + 2'
printf '%s\n' 'say: 40 + 2' | yuami run -
```

## Choose a command for a PDF, game, WAV file, or video

Choose a command that matches the function in the program.
For instance, giving an article a filename ending in `.mp4` does not turn it into a video.

| Task | Example command | Function and requirements |
| --- | --- | --- |
| Typeset an article | `yuami run -o paper.pdf paper.yu` | [`write_article` and fonts](./documents.md) |
| Open a game window | `yuami run game.yu` | [`game` and the `window` feature](./games.md) |
| Export a performance | `yuami wav song.yu -o song.wav` | [`write_audio` and `conduct`](./music.md) |
| Listen while editing | `yuami play song.yu --watch` | [The `playback` feature](./music.md) |
| Render a video | `yuami movie film.yu -o film.mp4` | [`write_movie` and the video tools](./video.md) |

## Try expressions with `repl` and inspect types with `:type`

Run `yuami repl` in a terminal to start an interactive session (REPL).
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
The REPL uses the same runtime as the Playground, so use `yuami run` for the [example that reads a file](./library.md).

## Start a REPL block after `my f n =` or `say:`

In a terminal or the Playground REPL, press Enter after `my f n =` or `say:`.
The prompt changes to `...` and the next line starts one level deeper (four spaces).
Pressing Enter after a line of code keeps its indentation.
Press Enter on a blank line to run the whole block.

On each line that shows only `...` below, leave the spaces in place and press Enter.
The first blank line defines `f` and the second runs `say`.

```text
yu> my f n =
...     my m = n + 1
...     m * 2
...
yu> say:
...     f 20
...
42
```

To align `else:` with `if`, delete the extra spaces before typing.
To discard the block, enter `:cancel` on a continuation line.
To leave blank lines between several definitions, enclose them in `:{` and `:}`.

## Use editor definitions in the Playground REPL

Enter `my double n = n * 2` in the [Playground](https://yuami.momota.pw/) editor and select **REPL** in the output pane.
Try these two [calls](./functions.md) to see how `:` changes which value gets doubled.

```text
yu> double 4 + 3
11
yu> double: 4 + 3
14
yu> :t double 4
int
```

Shift+Enter inserts a line break without submitting.
Press the up arrow on the first line to recall the previous input.
Esc cancels a pending block.

If the editor code has an error, the REPL starts with an empty session so you can still try expressions such as `1`.
Definitions you enter in the REPL remain available to subsequent entries.
Editing the source, switching examples, or using `:reset` clears those definitions.

## Show expression values with `--print-roots`

By default, `run` evaluates expressions without printing their values.
Add `--print-roots` to see the values of top-level expressions after the program’s own output.

```sh
yuami run --print-roots -e '40 + 2'
```

```text
run roots [42]
```

With `say: 40 + 2`, the program prints `42` and the command then prints `run roots [()]`.
The return value of `say` is `()`.

## Inspect public types with `check --types` and `--types-full`

`yuami check main.yu` checks the program without running it.
Place `--types` before the file name to see the types.
If `main.yu` defines `our label = "hello"` and `pub twice(n: int) = n + n`, the command prints two lines.

```sh
yuami check --types main.yu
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
yuami check --types-full main.yu
```

## Generate an API reference with `yuami doc`

Save this code in `main.yu`.
The line beginning with `--` is the [documentation comment](./syntax.md) for `first`.
For `ends`, enclose multiple Yumark paragraphs between lines of `---`.

```yuami-fragment
-- Return the first item wrapped in just, or nil for an empty list.
pub first = std::data::list::first

---
Return the **first and last** items as a pair.

For a single item, both halves of the pair hold the same value.
---
pub ends xs = (first xs, std::data::list::last xs)
```

<a href="/reference/examples/main.yu" download="main.yu">Download main.yu</a> ·
<a href="/reference/examples/api.html" target="_blank" rel="noopener">Open the generated API reference</a>

```sh
yuami doc main.yu
yuami doc --json main.yu
yuami doc --std -o doc/std.html
```

The first command creates `doc/index.html`.
Open it in a browser to see each declaration, its inferred type, and its comment.
The type of `first` is `list 'a -> opt 'a`, and the type of `ends` is `list 'a -> (opt 'a, opt 'a)`.
Paste the type into the search box to keep declarations containing that signature.
Add `--open` to open the output after the build.

The input defaults to `main.yu`.
The index includes `pub` declarations by default. Add `--private` to include `our` and `my` as well.
The command checks the source without running it or evaluating commands in comments.
If your build supports PDF output, `yuami doc --pdf` creates `doc/index.pdf`.

The second command writes a JSON array of declarations to standard output.
Entries include a `type` field when the compiler can display a type.
The third command indexes the [standard library](./library.md) bundled with your compiler.

## Pass script arguments after `--`

In `yuami run file -- arguments`, `args::get()` returns the arguments in order as a `list str`.
Save this example as `args.yu`.
With no arguments, `args::get()` returns an empty list.

```yuami
say: args::get()
```

```text
[]
```

Quote a string that contains spaces to pass it as one argument.
The script also receives `--verbose` as written because it follows `--`.

```sh
yuami run args.yu -- "red apple" --verbose
```

```text
[red apple, --verbose]
```

## Run tests in `mod test`

Each value definition in `mod test name:` defines one test.
A function with parameters on the left of `=` serves as a helper.
Use `expected assert_eq expression` to compare the result of the expression with the expected value.

Save this example as `prices.yu`.
The command `yuami run prices.yu` skips the tests and prints the result of `price 3`.

```yuami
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

The command `yuami test prices.yu` runs two tests, `empty` and `pair`.

```sh
yuami test prices.yu
```

```text
test result: 2 passed; 0 failed
```

Changing the expected value in `pair` to 200 produces `FAIL prices::pair` and `200 != 240` on standard error.
The remaining tests still run after a failure.
If any test fails, the command exits with status 1.

## Troubleshoot diagnostics

If `run` reports a type error, use `yuami check` on the same file.
This lets you inspect the reported location without repeating output or file writes.

| Message or symptom | What to check |
| --- | --- |
| `usage: yuami` | Give `run` only one input (a file, standard input, or `-e`). Put `--` before the script arguments. |
| `Unknown("twice")` | Check the spelling of `twice` and the [names imported with `use`](./modules.md). |
| `NonExhaustiveCase` | Check that the [`case` branches](./types.md) without `if` cover every possible input. |
| `ModuleLoad(Conflict(...))` | Look for more than one candidate with the same name in the [child module search paths](./modules.md). |
| `check` succeeds but a test fails | `check` skips `mod test`. Use `test` to find the failing test and check its expected value. |
