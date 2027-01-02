# Yuami reference

Look up Yuami 0.2.0-preview by task, symbol, or function name.
Combine search terms with spaces, as in `map list`.

<ReferenceLookup />

## Choose a project

Visit the [project gallery](./gallery.md) to see the results and download the programs.

| Project | First task | What you need |
| --- | --- | --- |
| [Documents and slides](./documents.md) | [Chart a bike ride in an illustrated PDF.](./first-document.md) | Try [Yumark in the browser](https://yuami.momota.pw/yumark/). Local typesetting needs fonts. |
| [Games](./games.md) | [Photograph an eclipse in Solar Snap.](./first-game.md) | A desktop build with the `window` feature to open a window. |
| [Music](./music.md) | [Compare two timbres in a WAV file.](./first-music.md) | The native CLI for WAV files. Direct playback also needs the `playback` feature. |
| [Video](./video.md) | [Animate a firefly in a three-second MP4.](./first-video.md) | A typesetting setup, Python with the video dependencies, FFmpeg and related tools. Dialogue also needs speech synthesis. |
| [Data analysis](./matrices.md) | [Compare echoes in three rooms in a PDF.](./first-chart.md) | The CLI for calculations and fonts for the PDF. |
| [Music and video](./video.md) | [Send out a ripple with each bell strike.](./first-sync.md) | The video setup above. No speech synthesis required. |

## Find a task

| Task | Where to look |
| --- | --- |
| Try an expression or a multiline definition | [The Playground and terminal REPL, line breaks, and indentation](./cli.md) |
| Inspect a type or run tests | [`:type`, `check --types`, and `test`](./cli.md) |
| Generate API documentation | [`yuami doc`, documentation comments, and inferred types](./cli.md) |
| Read a function type | [Parentheses, `->`, effect rows, and `where`](./types.md) |
| Continue an expression on the next line or document a declaration | [Indentation and comments](./syntax.md) |
| Pass arguments or chain calls | [Functions, lambdas, partial application, and named arguments](./functions.md) |
| Work out which operation comes first | [Operator precedence and whitespace](./operators.md) |
| Group values and match their shapes | [Types, `record`, `struct`, `enum`, and `case`](./types.md) |
| Write a loop, return early, or update a value | [`if`, `for`, `return`, and references](./control.md) |
| Use names from another file | [`mod`, `use`, `my`, `our`, and `pub`](./modules.md) |
| Implement the same operation for different types | [`role`, `impl`, `where`, and `derives`](./roles.md) |
| Enumerate answers or resume a computation | [`each`, `guard`, `act`, and `catch`](./effects.md) |
| Transform items, sum values, or remove duplicates | [Lists, ranges, `map`, `fold`, and sets](./collections.md) |
| Handle missing values or failures | [`opt`, `result`, `error`, and `fail`](./errors.md) |
| Split a string or read JSON | [Strings, regular expressions, and JSON](./text.md) |
| Parse part of the input | [Parsers, `rule`, and `read_prefix`](./parsers.md) |
| Multiply matrices or summarize CSV data | [Arrays, vectors, statistics, and missing values](./numeric.md) |
| Join tables or total sales by shop | [Data frames, `join_left`, and `grouped`](./dataframes.md) |
| Match columns by ID or find principal components | [Labeled matrices, sparse matrices, and PCA](./matrices.md) |
| Click a moving object in a game | [Sprites, cameras, and coordinate transforms](./sprites.md) |
| Read a file or find a library for a task | [Standard library and example programs](./library.md) |

## Look up a symbol

The same symbol can have different meanings depending on where it appears.

| Symbol | How to read it |
| --- | --- |
| `:` | [`say: x + y` passes the whole expression as an argument.](./functions.md) [`x: int` specifies a type.](./types.md) |
| `::`, `.` | [`m::name` looks up a name in a module.](./modules.md) [`x.name` selects a field or method.](./roles.md) |
| `$`, `&` | [`$x` reads the value, `&x` passes the reference, and `&x = 3` updates it.](./control.md) |
| `\.meth` | [`\.add(1)` is short for `\x -> x.add(1)`.](./functions.md) |
| `==`, `!=`, `<=`, `>=` | [Compare values for equality or order.](./operators.md) |
| `xs[1..]` | [Take the part of the list from position 1 through the end.](./collections.md) |
| `..`, `..<` | [`1..3` includes 3 and `1..<3` excludes it.](./collections.md) [In a record, `..` supplies the remaining fields.](./types.md) |
| `\`, `->`, `\|` | [`\x -> x + 1` builds a function. `3 \| f` passes 3 to `f`.](./functions.md) |
| `[ ]` | [`[1, 2]` is a list.](./collections.md) [In `[out] ()`, `[out]` is an effect row.](./effects.md) |
| `%{ }`, `~"..."` | [Insert a value into a string.](./text.md) [Extract a value from a string.](./parsers.md) |

## Run the examples

For examples with standard output, save one program at a time as `main.yu` and run `yuami run main.yu`.
The block below each example shows the expected output in order.
Follow the instructions in each section for programs that open a window or produce files such as PDFs and WAVs.
For examples that read files, use the input files listed with the example.

For a first program, start with the [guide](https://yuami.momota.pw/guide/).
To look up a public declaration, see [how to read the library index](./library.md).
Syntax and the way the compiler prints types can change during the preview.
The [language specification (in Japanese)](https://github.com/momota1029/yuami/tree/main/spec) tracks which rules are settled.
