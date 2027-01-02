# Yuami

Yuami is a functional scripting language with type inference and algebraic effects.
Use one calculation to draw a chart and write the sentence that explains it.
The same [drawing library](lib/std/mark/drawing.yu) can animate a musical score or draw the screen of a desktop game.

**[Try the sunlight experiment](https://yulang.momota.pw/sunlight/)** · [Try Yuami](https://yulang.momota.pw/) · [Try Yumark](https://yulang.momota.pw/yumark/) · [Guide](https://yulang.momota.pw/guide/) · [Reference](https://yulang.momota.pw/reference/) · [Install](#installing) · [日本語](README.ja.md)

## Which group has heavier plants?

Of eight fictional plants, four get fertilizer A and four get B.
On average, the plants in group A weigh 0.5 g more. [Open the paper](https://yulang.momota.pw/sunlight/) and choose **1 h**, then **2 h**, as the minimum sunlight.

[<img src="examples/yumark_statistics/sunlight/plants-0.png" width="411" alt="For all eight plants, the mean is 0.5 g higher in A.">](https://yulang.momota.pw/sunlight/)
[<img src="examples/yumark_statistics/sunlight/plants-2.png" width="411" alt="With at least two hours of sunlight, the mean is 0.5 g higher in B.">](https://yulang.momota.pw/sunlight/)

Watch the sentence above the chart. The groups draw even, then B pulls ahead by 0.5 g.

Yumark is Yuami's markup notation. In this excerpt, two functions share the same result, `data`.
`summary` turns it into prose and `weights` draws the bars.

```yuami
\my data = sample cutoff;
\my label = cutoff.show;
Sunlight ≥ \label; h. \summary(data).

\weights(plants, data)
```

One [manuscript](examples/yumark_statistics/sunlight/main_en.yu) produces a [printable PDF](https://yulang.momota.pw/sunlight/paper.pdf) and an HTML page with all five choices typeset in advance.

[Analysis and tests](examples/yumark_statistics/sunlight/plants.yu) · [Chart](examples/yumark_statistics/sunlight/chart.yu) · [Build the paper](#building)

## Group 60,000 sales records by store

The [sales script](notes/verification/register-throughput/groups/mixed/table.yu) opens a CSV file, groups the rows by store and formats counts, quantities and revenue for 1,000 stores.
In [one benchmark](notes/verification/register-throughput/groups/mixed/plain.md), that took a median of **4.91 ms** over 63 runs after warm-up, excluding startup and compilation.

See the [statistics library](examples/stats/README.md) in use in papers on [regression with a confidence band](examples/yumark_statistics/main.yu) and [principal component analysis](examples/yumark_statistics/pcatools.yu).

## See a melody and play a game

[<img src="examples/yumark_movie/previews/paperbeat.jpg" width="420" alt="PAPER BEAT, a film about composing music in a typesetting language.">](examples/yumark_movie/previews/paperbeat.mp4?raw=true)
[<img src="examples/window/chimes.png" width="360" alt="CHIMES. Drop a marble to light up five pins.">](examples/window/README.md)

- [Watch PAPER BEAT](examples/yumark_movie/previews/paperbeat.mp4?raw=true) (44 seconds, Japanese narration). Four seconds in, follow the yellow dot.
  Change one number in the [script](examples/yumark_movie/paperbeat.yu) and the dot moves up or down with the pitch.
  [Video tools and voice credits](examples/yumark_movie/README.md)
- [Play CHIMES](examples/window/README.md). Drop a marble to light all five pins.
  Hit a pin on the left and you hear it on the left. A softer impact makes a quieter sound.
  The [game](examples/window/chimes.yu) needs a desktop build with the `window` feature.

## How can one click go both ways?

In [this program](examples/window/replay.yu), `aim` calls `click()` once.

```yuami
use std::window::*
use std::mark::drawing::*

my aim() =
    my p = click()
    if p.x < 320: "left" else: "right"

my try_both(body: [pointer] _) = catch body:
    pointer::read _, k -> [k (120,180), k (520,180)]
    result -> [result]

say: try_both: aim()
```

```text
[left, right]
```

No window opens. The handler in `catch` intercepts the input request and runs the rest of the computation, `k`, twice.
It supplies coordinates on the left, then on the right.
The `pointer` effect also appears in the type of the computation that `try_both` accepts.

<details>
<summary>Explore every branch and inspect the inferred types</summary>

In Yuami, early return, loops, mutable variables, exceptions, and even
nondeterministic search are ordinary effects. Types are inferred, and a
function's type shows which effects it may raise.

```yuami
{
    my a = each 1..15
    my b = each a..15
    my c = each b..15
    guard: a * a + b * b == c * c
    (a, b, c)
}.list.say
```

```text
[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]
```

`each` picks one value, `guard:` drops the branches where the condition fails,
and `.list` collects every result.

You can declare effects yourself. Here the handler calls the continuation `k`
twice, so one run of straight-line code explores all eight paths:

```yuami
act flip:
    our coin: () -> bool

pub all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]

my paths = all_paths:
    my a = if flip::coin(): 1 else: 0
    my b = if flip::coin(): 10 else: 0
    my c = if flip::coin(): 100 else: 0
    a + b + c
say paths
```

```text
[111, 11, 101, 1, 110, 10, 100, 0]
```

`yuami check --types` shows the inferred type. `all_paths` takes a computation
that may raise `flip`, and leaves only the remaining effects `'r`:

```text
all_paths: 'a [flip, 'r] -> ['r] list 'a
```

</details>

What can a type checker infer from two calls to the same function?
[Three research notes in Japanese](papers/type-theory/) explore
[type inference in Yulang and Koka](papers/type-theory/yulang-inference-ja.pdf),
[handlers through computation trees](papers/type-theory/yulang-effects-ja.pdf), and
[a progress dot that changes an amount in a CSV file](papers/type-theory/yulang-type-theory-ja.pdf).
Each note includes runnable examples.

## Typeset a paper with Yumark

You can write the text of a paper, its
equations and the code that draws its figures in a single `.yu` file.
Here a `for` loop draws a rose for each value of `k`. The roses on either
side have `k` petals each. The one in the middle has eight.

<img src="examples/yumark_graphics/roses.png" width="555" alt="The equation r = cos(kθ) above three rose curves with 3, 8 and 5 petals.">

[Open Yumark in your browser](https://yulang.momota.pw/yumark/). Turn on
**Edit on page** to type directly on the typeset page, then choose **PDF**
to export your work.

[Open Yumark Projects](https://yulang.momota.pw/yumark/projects/?lang=en) to organize manuscripts in folders.
Projects are saved in this browser. To continue on another device, choose **Download ZIP**,
include **Source files** and use **Import** on the other device.

<details>
<summary>Draw the roses yourself</summary>

Replace the contents of the sample `main.yu` with the code below.
The manuscript starts after `...`. The command `\roses;` places the drawing
below the equation.

```yuami
use std::mark::format::*
use std::mark::article::*
use std::mark::drawing::*
use std::mark::plot::*

my teal = pen(width=70, fill=just:ink 211 244 238, ink 0 105 116)
my roses = drawing 36000 11000:
    for k in 3..5:
        my point_at t = polar(5000*cos_deg(k*t), t)
        scope translate(6000+12000*(k-3), 5500):
            paint teal: polyline: samples 360 0 360 point_at

write_article manuscript::get()

...

$$ r = cos(k theta) quad (k = 3, 4, 5) $$

\roses;
```

Change `samples 360 0 360` to `samples 24 0 360` and watch the petals turn angular.

</details>

[Bilingual research note](examples/yumark_notes/main.yu) · [Sample paper](examples/yumark_article/en/main.yu) · [Slides](examples/yumark_slides/) · [Math in HTML](examples/yumark_math.yu) · [More examples](examples/README.md#図形接続グラフを組版する) · [Yumark specification](spec/yumark.md) (Japanese)

## Status

This is **Yuami 0.2.0-preview**, a rewrite of the type inference and runtime.
The examples and commands here target `main`. Some features may be missing from published releases, and syntax and type display may still change.

- The language specification is [`spec/`](spec/) (in Japanese). It is the
  authority on the language's meaning; the Rust implementation follows it.
- The core of type inference is formalized in Lean ([`lean/`](lean/)). A
  soundness theorem for part of the core is proven; a single theorem that
  covers the whole language is not proven yet.
- The previous implementation (Yulang2) ends at the tag
  [`yulang2-final`](https://github.com/momota1029/yuami/tree/yulang2-final).
  Its releases are `v0.1.0-alpha.*`.

## Installing

```sh
curl -fsSL https://yulang.momota.pw/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://yulang.momota.pw/install.ps1 | iex
```

The installer adds `~/.yuami/bin` to `PATH`. If `~/.yulang` already exists, it uses that directory instead.
Yuami was previously called Yulang. Both `yuami` and `yulang` run the same CLI.
You can keep your `.yu` files, `yulang.lock`, editor settings and Yumark code blocks.
The guide highlights Markdown code blocks tagged `yuami` or `yulang`.
The installer also makes the new commands available for older releases.
Their help and version output still use the old name.
The installer and binaries built from this revision accept `YUAMI_` settings.
They use the corresponding `YULANG_` setting when the new one is unset.
Older binaries still read `YULANG_` settings.
Starting with 0.2.0-preview.2 the same archive also installs
[`yuami-lsp`](apps/yulang-lsp/README.md) for [Zed](https://github.com/momota1029/yulang-zed)
and other LSP clients. Restart the editor after upgrading.
Build the [`yuami-dap` debug adapter](apps/yulang-dap/README.md) from source to set breakpoints, step through calls and inspect variables.
For [VS Code](apps/vscode/README.md), install the VSIX for the extension host
from the release assets. It includes live Yumark typesetting, fonts and PDF export.
Archives for Linux (x86_64), macOS (Intel and Apple Silicon), and Windows are
on the [releases page](https://github.com/momota1029/yuami/releases).
`scripts/uninstall.sh` (or `uninstall.ps1`) removes it.

## Building

To build the command-line tool from source:

```sh
cargo build --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yuami --bin yumark-app --example math_pdf
./target/release/yuami run examples/window/replay.yu
```

The click example prints `[left, right]`.

For a native build with the same prechecked statistics and typesetting modules as the release, run the following command in Bash. It runs the compiler once to generate type information and embeds it in the executable. The CLI can reuse it on the first run when the imports and compilation settings match.

```sh
bash scripts/release/build-checked.sh -p yumark-app --bin yumark-app --example math_pdf
```

With the [typesetting fonts](#typeset-a-yumark-manuscript) installed, you can also build the paper above.

```sh
src=examples/yumark_statistics/sunlight/main_en.yu
./target/release/yuami test "$src"
./target/release/yuami paper --strip-source "$src" sunlight.html \
    "0 h" "1 h" "2 h" "3 h" "4 h"
./target/release/yuami -o sunlight.pdf "$src"
```

```text
yuami [run] [-o PATH] [--print-roots] FILE   run a program
yuami repl [--depth N]                       start an interactive session
yuami check [--types] FILE                   type-check, and print the types of pub bindings
yuami test FILE                              run the tests in a file
yuami movie [OPTIONS] FILE                   render a movie from a Yumark manuscript
yuami web [--standalone | [--external-js] [--precompute]] APP.yu [[-o] PAGE.html]
yuami paper [--external-js] [--strip-source] [--lazy-data] ARTICLE.yu [[-o] PAGE.html]
yuami paper [--external-js] [--strip-source] [--slider INITIAL] ARTICLE.yu [-o] PAGE.html CHOICE ...
yuami paper [--standalone | --external-js] [--strip-source] --input [LABEL=]NAME ... [--preset VALUES ...] ARTICLE.yu [[-o] PAGE.html]
```

`-` reads the program from standard input, and `-e SOURCE` runs a one-liner.

### Try an expression

Open the **REPL** tab in the [Playground](https://yulang.momota.pw/) to use
definitions and imports from the editor. Try putting `my twice x = x + x` in
the editor, then enter `twice 21` in the REPL and press Enter to get `42`.
Use Shift+Enter for a new line and ↑ for history. Switching tabs keeps your
session. Editing the source, choosing another example, or pressing Stop or
Reset in the REPL clears it.

Run `yuami repl`, or just `yuami` in a terminal. Definitions stay in scope.
Use `:type` to inspect a type without running the expression.

```text
yu> my twice x = x + x
yu> twice 21
42
yu> :type twice 21
int
yu> :quit
```

Start a block with `{`. The REPL runs it as soon as you enter the matching `}`.
Blank lines are fine inside the block. Names defined there stay local to it.

```text
yu> {
...     my x = 40
...     x + 2
... }
42
```

To enter several definitions together and keep them in scope, put `:{` and `:}`
on separate lines around them. For an indented definition, press Enter after
`=`, indent the body, and finish with a blank line. Use `:cancel` to discard the
current input, `:reset` to start over, and `:help` for commands.

Each entry reruns the accepted script with the Playground host. Only new output
appears. The session keeps its previous source if an entry fails. Native file
operations, network access and the clock are unavailable. Use `yuami run` for
those. Piping a program to `yuami` still runs it as a single script.

### Publish HTML

An archive built from this revision includes `yumark-app` and `math_pdf`
beside `yuami`. From the unpacked directory, try the bundled examples
with the following commands. Use the edition with fonts for the papers
if you have no local typesetting fonts.

```sh
bin/yuami web --precompute share/yulang/examples/web/variance.yu -o sphere.html
bin/yuami web share/yulang/examples/web/latency.yu -o log.html
logs=share/yulang/examples/config-file-text
bin/yuami run "$logs/errors.yu" -- "$logs/events.txt"
bin/yuami run "$logs/report.yu" -- "$logs/access.txt" "$logs/events.txt" > report.html
YUAMI_BIN="$PWD/bin/yuami" bash "$logs/latency/build.sh"
bin/yuami paper --strip-source --slider "30 ms" share/yulang/examples/paper/threshold.yu \
    threshold.html "7 ms" "30 ms" "41 ms" "42 ms" "50 ms" "80 ms"
article=share/yulang/examples/paper
bin/yuami paper --strip-source "$article/projection.yu" -o projection.html
bin/yuami paper --strip-source --input "p=p.txt" --input "q=q.txt" --preset 2,2 --preset 2,1 "$article/circle.yu" circle.html
bin/yuami paper --strip-source --input "ms=limit.txt" --input requests.txt --preset 42 --preset 50 "$article/response.yu" response.html
```

`errors.yu` reads the file line by line with `~"{stamp = ..}|{level = ..}|{message = ..}"`.
It prints the two `ERROR` entries and their count in the terminal. The message
keeps any further `|` characters. `report.yu` reads both files and writes a static HTML
summary with the slowest request and the first error. Review the message before publishing it.

`latency/build.sh` prints the directory containing `index.html` and `index.pdf`.
Only the counts and sums from the two sample logs go to the typesetter.
Move the slider from 41 to 42 ms to see the count drop from 9 to 6 out of 20.

The first screen is readable without JavaScript. In `threshold.html`, moving
the slider switches between typeset charts and fractions. In `projection.html`,
select `(7,3)` in the text and the jump at the center of the graph disappears.

For input ranges declared with `std::mark::inputs`, the HTML file includes
all the typeset alternatives. You can save it and use the controls offline.
In `projection.html`, you can move either slider one step from the initial
setting, jump to either end or follow an example in the text while the file
is still loading. Other changes may have to wait for the rest of that file.

To transfer the alternatives only when needed, add `--lazy-data` and keep
`yumark-choices-*.js` beside the HTML. This makes an extra request on the
first change or when opening a link such as `projection.html#d=7&k=3`.
With `--external-js`, also keep `yumark-events-*.js` beside the HTML.

In `circle.html`, swap 1 and 2. The point reflects across the vertical axis.
The fraction for its first coordinate changes from 3/5 to −3/5 and remains selectable.
In `response.html`, append `GET /api/猫 took 68 ms` and set the limit to
50. The article now shows 2/4 and 140 ms. You can also drop a UTF-8 file
on the log field. The calculation runs in the browser.

Use `--preset` to precompute common edits. List all numeric fields in
input order, separated by commas. Setting the limit to 42 with the
original log uses the result in the HTML. Editing the log or entering
an unlisted combination loads Wasm on demand.

Publish free-input pages with their neighboring `yumark-*.js` files, or
add `--standalone` to get a single HTML file. Treat the entire manuscript,
comments and initial data as public. `--strip-source` removes source
locations only. Use public sample data. Reader edits stay on the device.

If your host blocks inline scripts, add `--external-js` to `paper` or
`web --precompute` and serve the generated JavaScript beside the HTML.
For free input, `--external-js` needs HTTP(S) and permission to run
WebAssembly in a same-origin worker. It cannot be combined with `--standalone`.

Building from source requires the Rust Wasm target for free input.
The repository's [build and deployment guide](apps/yumark-app/web/README.md)
also shows how to parse the same log format from files in the terminal.

### Run a saved program again

`yuami run main.yu` can reuse checked instructions for programs that import
modules and pass all checks before running on the register machine. Opening
or saving a file in the matching language server can prepare the first run.
Each invocation repeats module selection. A change to the build, a selected
path or any source text triggers ordinary checking, including unused declarations.
Initializers and output run every time.

The local cache includes unencrypted copies of saved source text. Unsaved
edits stay in the editor session. Set `YUAMI_CACHE=off` before starting both
the CLI and the editor to disable sharing. To clear existing entries, delete
the cache directory for your account. Uninstalling keeps the cache unless you
pass `--purge-cache` to the shell uninstaller or `-PurgeCache` to the PowerShell
uninstaller. These options also remove legacy Yulang artifacts.

- Linux uses `$XDG_CACHE_HOME/yulang/checked`, defaulting to `~/.cache/yulang/checked`.
- macOS uses `~/Library/Caches/yulang/checked`.
- Windows uses `%LOCALAPPDATA%\yulang\checked`.

The cache holds up to 64 entries of at most 4 MiB each, plus authentication
data. Use a private cache directory. On Unix the cache root must belong to
your account and deny writes by other users and groups. The `yulang` and `checked`
subdirectories must be private. An unavailable cache causes a full check.
Typesetting, host operations such as file access and clock reads, and programs
with checks after execution stay outside the cache. `yuami check` and
`yuami test` always check the current sources.

### Typeset a Yumark manuscript

```sh
yuami examples/yumark_article/main.yu
yuami run examples/yumark_article/main.yu -o paper.pdf
```

`run` is optional. When the manuscript calls `write_article manuscript::get()`,
the first command creates `main.pdf` next to the source. The second creates
`paper.pdf` in the working directory. The program can ignore the suggested
output path. Standard output and arguments after `--` are unchanged.

For PDF and slide output without TeX, download the `yuami-with-fonts` archive (`yulang-with-fonts` on earlier releases)
for your platform from [Releases](https://github.com/momota1029/yuami/releases).
Extract the whole directory and keep `bin` and `share` together. The portable
archive includes the fonts used in the VS Code preview and their licenses.
The smaller CLI archive and command-line installers use separate fonts.
To select your own fonts, set `YUMARK_FONTS` to a directory containing
`latinmodern-math.otf`, `HaranoAjiMincho-Regular.otf` and `HaranoAjiGothic-Medium.otf`.
When unset, the CLI looks in `share/yulang/fonts` under the same installation
prefix as `bin/yuami`, then asks `kpsewhich` for any missing files.
See the [verification steps](notes/verification/yumark-latin-modern.md) (in Japanese).

For two columns and full-width figures or tables, see the
[journal example](examples/yumark_journal/README.md).
To produce editable LaTeX, select the writer in the
[LaTeX example](examples/yumark_latex/main.yu) and run the same CLI.

```sh
yuami examples/yumark_latex/main.yu -o paper.tex
pdflatex -no-shell-escape paper.tex
pdflatex -no-shell-escape paper.tex
```

The first line of the generated file identifies the engine. The Japanese
example uses XeLaTeX. See [supported elements and limits](examples/yumark_latex/README.md).

For build instructions, see the [playground and guide](web/docs/README.md)
and the [reference](web/reference/README.md).

## Repository layout

| Path | Contents |
|---|---|
| [`spec/`](spec/) | Language specification (Japanese) |
| [`lean/`](lean/) | Lean formalization of the inference core |
| [`crates/yu-syntax`](crates/yu-syntax/), [`crates/chasa-recover`](crates/chasa-recover/) | Parser |
| [`crates/yu-core`](crates/yu-core/) | Type inference, VM, standard prelude, and the `yuami` CLI |
| [`apps/yu-playground`](apps/yu-playground/) | WebAssembly entry point for the playground |
| [`web/`](web/) | Website with playground, guide and reference |
| [`examples/`](examples/) | Example programs |
| [`web/reference/`](web/reference/en/reference/index.md) | Language reference and standard library index (English and Japanese) |
| [`syntax-reference/`](syntax-reference/) | Syntax reference (English and Japanese) |
| [`notes/`](notes/) | Design notes and verification records |

Development happens on `main`, and the website is rebuilt from it.

## Why Yuami?

Yuami (湯浴み, “bathing”) owes its name to Yukiyu, the author's teddy bear, who loves taking baths.
Its predecessors, Yuki and Yulang, were also named after Yukiyu.

## License

Licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.
