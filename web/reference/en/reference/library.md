# Finding standard library functions

Standard library paths start with `std::`.
Search the [declaration index](./index.md) by function name, file name such as `text/str.yu`, or module path such as `std::data::map`.

## Import common functions

`say` and `each` are available without an import.
Import a long name such as `std::text::str::split_once` with [`use`](./modules.md) to call the function by its short name.

```yuami
use std::text::str::split_once

say: split_once "key=red=blue" "="
say: split_once "abc" "="
```

```text
just ("key", "red=blue")
nil
```

If two functions share a name, give one an alias with `use std::text::str::split_once as divide`.

| Task | Names to look up | Reference |
| --- | --- | --- |
| Read the first or last element safely | `first`, `last` | [Lists](./collections.md) |
| Look up a value by key | `std::data::map::get` | [Maps and sets](./collections.md) |
| Chain operations that can fail | `and_then`, `unwrap_or` | [Results and errors](./errors.md) |
| Search a string | `std::text::regex::find` | [Regular expressions](./text.md) |
| Read JSON | `std::data::json::parse` | [Strings and text processing](./text.md) |
| Read a value at the start of the input | `std::text::parse::read_prefix` | [Parsers](./parsers.md) |
| Find solutions that meet a condition | `each`, `guard`, `once` | [Search](./effects.md) |
| Summarize data | `std::stats`, `std::bioc::matrix` | [Arrays, matrices, and statistics](./numeric.md) |

## Read settings with `std::text::config`

`parse` reads configuration text from a string.
Pass a section name and a key to `get` to retrieve the last value set for that key, wrapped in `just`.
A missing key gives `nil`.

```yuami
my cfg = std::text::config::parse "mode=dev\n[server]\nport=8000\nport=9000"
say: cfg.get "" "mode"
say: cfg.get "server" "port"
say: cfg.get "server" "name"
```

```text
just "dev"
just "9000"
nil
```

Use an empty section name for keys before the first section heading.
Even numeric settings come back as strings.
Use [`to_int`](./errors.md) to convert a string to an integer.

## Process a file line by line with `std::io::file`

`fold_lines` takes a path, an initial value, and a function that receives the result so far and one line.
Reading a file requires a runtime with file access.

Run this example with the CLI from the repository root to count nonblank lines in the [sample configuration file](https://github.com/momota1029/yuami/blob/main/examples/config-file-text/sample.conf).

```yuami
my path = std::text::path::of_bytes: std::text::str::to_bytes "examples/config-file-text/sample.conf"
say: std::io::file::fold_lines path 0: \count line ->
    if line.trim == "": count else: count + 1
```

```text
5
```

The count includes comments.
If a line ends in a newline, the function receives that newline too.
To read the entire file into a single string, use `std::io::file::read_text path`.
Both operations raise `io_err` if the read fails.

## Find source files and examples by task

Some operations depend on the runtime.
The source files and examples below show which files and build steps each task needs.

| Task | Source files and examples |
| --- | --- |
| Command-line arguments and tests | [`args::get` and `mod test`](./cli.md) |
| Files and log summaries | [Summarize logs with `fold_lines`](https://github.com/momota1029/yuami/blob/main/examples/config-file-text/log_stats.yu) |
| HTTP, time, and tasks | [`std::io::http`](https://github.com/momota1029/yuami/blob/main/lib/std/io/http.yu), [`std::time`](https://github.com/momota1029/yuami/blob/main/lib/std/time.yu), [`std::control::task`](https://github.com/momota1029/yuami/blob/main/lib/std/control/task.yu) |
| Statistics, missing data, and principal component analysis | [Statistical functions](https://github.com/momota1029/yuami/blob/main/examples/stats/README.md) and [annotated matrices](https://github.com/momota1029/yuami/blob/main/examples/bioc/README.md) (in Japanese) |
| Typesetting, PDFs, and graphics in Yumark | [From manuscript to PDF](./documents.md), [Article manuscript](https://github.com/momota1029/yuami/blob/main/examples/yumark_article/main.yu), [graphics](https://github.com/momota1029/yuami/blob/main/examples/yumark_graphics/README.md), and [statistical plots](https://github.com/momota1029/yuami/blob/main/examples/yumark_statistics/README.md) (in Japanese) |
| Games, input, and physics | [Drawing and input](./games.md) and [window examples](https://github.com/momota1029/yuami/blob/main/examples/window/README.md) (in Japanese) |
| Music, WAV files, and playback | [Scores and performances](./music.md) and [a sample performance](https://github.com/momota1029/yuami/blob/main/examples/yumark_movie/band.yu) |
| Video and MP4 files | [Scenes and timing](./video.md) and [Yumark videos](https://github.com/momota1029/yuami/blob/main/examples/yumark_movie/README.md) (in Japanese) |

## Read the declaration index

Lines beginning with `pub` in the search results show the opening of each declaration from [`lib/std`](https://github.com/momota1029/yuami/tree/main/lib/std).
In `pub xs.map f`, the receiver is `xs`, the method is `map`, and the argument is `f`.
If a declaration has a [documentation comment](./syntax.md), the index shows its English translation below the declaration when available.
Otherwise it shows the original comment.
When the compiler can display the type of a reference to a public function, it appears below the declaration.
Search for `list 'a -> opt 'a` to find `first` and `last`. Type searches match the displayed text.
To see the inferred type for a particular call, run [`check --types`](./cli.md).

The index covers top-level `pub` declarations in each file and the `pub` methods and operations directly inside them.
It excludes `pub use` re-exports, implementations inside `impl`, individual fields, enum constructors, and compiler built-ins.
The file name points to the original declaration.
For the import or method syntax to use at the call site, follow the examples for that topic.
