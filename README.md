# Yulang

A functional core with algebraic effects, shaped by lightweight scripting syntax.

**[Try Yulang](https://yulang.momota.pw/)** · **[Try Yumark](https://yulang.momota.pw/yumark/)** · [Guide](https://yulang.momota.pw/guide/) · Japanese: [README.ja.md](README.ja.md)

In Yulang, early return, loops, mutable variables, exceptions, and even
nondeterministic search are ordinary effects. Types are inferred, and a
function's type shows which effects it may raise.

```yulang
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

```yulang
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

`yulang check --types` shows the inferred type. `all_paths` takes a computation
that may raise `flip`, and leaves only the remaining effects `'r`:

```text
all_paths: 'a [flip, 'r] -> ['r] list 'a
```

What can a type checker infer from two calls to the same function?
[Three research notes in Japanese](papers/type-theory/) explore
[type inference in Yulang and Koka](papers/type-theory/yulang-inference-ja.pdf),
[handlers through computation trees](papers/type-theory/yulang-effects-ja.pdf), and
[a progress dot that changes an amount in a CSV file](papers/type-theory/yulang-type-theory-ja.pdf).
Each note includes runnable examples.

## Typeset a paper with Yumark

Yumark is Yulang's markup notation. You can write the text of a paper, its
equations and the code that draws its figures in a single `.yu` file.
Here a `for` loop draws a rose for each value of `k`. The roses on either
side have `k` petals each. The one in the middle has eight.

<img src="examples/yumark_graphics/roses.png" width="555" alt="The equation r = cos(kθ) above three rose curves with 3, 8 and 5 petals.">

[Open Yumark in your browser](https://yulang.momota.pw/yumark/). Turn on
**Edit on page** to type directly on the typeset page, then choose **PDF**
to export your work.

<details>
<summary>Draw the roses yourself</summary>

Replace the contents of the sample `main.yu` with the code below.
The manuscript starts after `...`. The command `\roses;` places the drawing
below the equation.

```yulang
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

This is **Yulang 0.2.0-preview**, a rewrite of the type inference and runtime.
It is a preview: the examples in the guide and the playground run, but parts of
the language do not work yet, and syntax and type display may still change.

- The language specification is [`spec/`](spec/) (in Japanese). It is the
  authority on the language's meaning; the Rust implementation follows it.
- The core of type inference is formalized in Lean ([`lean/`](lean/)). A
  soundness theorem for part of the core is proven; a single theorem that
  covers the whole language is not proven yet.
- The previous implementation (Yulang2) ends at the tag
  [`yulang2-final`](https://github.com/momota1029/yulang/tree/yulang2-final).
  Its releases are `v0.1.0-alpha.*`.

## Installing

```sh
curl -fsSL https://yulang.momota.pw/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://yulang.momota.pw/install.ps1 | iex
```

This installs `yulang` in `~/.yulang/bin` and adds the directory to `PATH`.
Starting with 0.2.0-preview.2 the same archive also installs
[`yulang-lsp`](apps/yulang-lsp/README.md) for [Zed](https://github.com/momota1029/yulang-zed)
and other LSP clients. Restart the editor after upgrading.
For [VS Code](apps/vscode/README.md), install the VSIX for the extension host
from the release assets. It includes live Yumark typesetting, fonts and PDF export.
Archives for Linux (x86_64), macOS (Intel and Apple Silicon), and Windows are
on the [releases page](https://github.com/momota1029/yulang/releases).
`scripts/uninstall.sh` (or `uninstall.ps1`) removes it.

## Building

To build the command-line tool from source:

```sh
cargo build --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yulang --bin yumark-app --example math_pdf
./target/release/yulang run examples/01_struct_with.yu
```

```text
yulang [run] [-o PATH] [--print-roots] FILE   run a program
yulang check [--types] FILE                   type-check, and print the types of pub bindings
yulang test FILE                              run the tests in a file
yulang web [--standalone | [--external-js] [--precompute]] APP.yu [[-o] PAGE.html]
yulang paper [--external-js] [--strip-source] [--slider INITIAL] ARTICLE.yu [[-o] PAGE.html [CHOICE ...]]
yulang paper [--standalone | --external-js] [--strip-source] --input [LABEL=]NAME ... [--preset VALUES ...] ARTICLE.yu [[-o] PAGE.html]
```

`-` reads the program from standard input, and `-e SOURCE` runs a one-liner.

### Publish HTML

An archive built from this revision includes `yumark-app` and `math_pdf`
beside `yulang`. From the unpacked directory, try the bundled examples
with the following commands. Use the edition with fonts for the papers
if you have no local typesetting fonts.

```sh
bin/yulang web --precompute share/yulang/examples/web/variance.yu -o sphere.html
bin/yulang web share/yulang/examples/web/latency.yu -o log.html
logs=share/yulang/examples/config-file-text
bin/yulang run "$logs/errors.yu" -- "$logs/events.txt"
bin/yulang run "$logs/report.yu" -- "$logs/access.txt" "$logs/events.txt" > report.html
YULANG_BIN="$PWD/bin/yulang" bash "$logs/latency/build.sh"
bin/yulang paper --strip-source --slider "30 ms" share/yulang/examples/paper/threshold.yu \
    threshold.html "7 ms" "30 ms" "41 ms" "42 ms" "50 ms" "80 ms"
article=share/yulang/examples/paper
bin/yulang paper --strip-source --input "p=p.txt" --input "q=q.txt" --preset 2,2 --preset 2,1 "$article/circle.yu" circle.html
bin/yulang paper --strip-source --input "ms=limit.txt" --input requests.txt --preset 42 --preset 50 "$article/response.yu" response.html
```

`errors.yu` reads the file line by line with `~"{stamp = ..}|{level = ..}|{message = ..}"`.
It prints the two `ERROR` entries and their count in the terminal. The message
keeps any further `|` characters. `report.yu` reads both files and writes a static HTML
summary with the slowest request and the first error. Review the message before publishing it.

`latency/build.sh` prints the directory containing `index.html` and `index.pdf`.
Only the counts and sums from the two sample logs go to the typesetter.
Move the slider from 41 to 42 ms to see the count drop from 9 to 6 out of 20.

The first screen is readable without JavaScript. In `threshold.html`, moving
the slider switches between typeset charts and fractions. In `circle.html`,
swap 1 and 2. The point reflects across the vertical axis. The fraction
for its first coordinate changes from 3/5 to −3/5 and remains selectable.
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

`yulang run main.yu` can reuse checked instructions for programs that import
modules and pass all checks before running on the register machine. Opening
or saving a file in the matching language server can prepare the first run.
Each invocation repeats module selection. A change to the build, a selected
path or any source text triggers ordinary checking, including unused declarations.
Initializers and output run every time.

The local cache includes unencrypted copies of saved source text. Unsaved
edits stay in the editor session. Set `YULANG_CACHE=off` before starting both
the CLI and the editor to disable sharing. To clear existing entries, delete
the cache directory for your account. Uninstalling keeps the cache unless you
pass `--purge-cache` to the shell uninstaller or `-PurgeCache` to the PowerShell
uninstaller. These options also remove legacy Yulang artifacts.

- Linux uses `$XDG_CACHE_HOME/yulang/checked`, defaulting to `~/.cache/yulang/checked`.
- macOS uses `~/Library/Caches/yulang/checked`.
- Windows uses `%LOCALAPPDATA%\yulang\checked`.

The cache holds up to 64 entries of at most 4 MiB each, plus authentication
data. Use a private cache directory. On Unix the cache root must belong to
your account and deny writes by other users and groups. The two Yulang
subdirectories must be private. An unavailable cache causes a full check.
Typesetting, host operations such as file access and clock reads, and programs
with checks after execution stay outside the cache. `yulang check` and
`yulang test` always check the current sources.

### Typeset a Yumark manuscript

```sh
yulang examples/yumark_article/main.yu
yulang run examples/yumark_article/main.yu -o paper.pdf
```

`run` is optional. When the manuscript calls `write_article manuscript::get()`,
the first command creates `main.pdf` next to the source. The second creates
`paper.pdf` in the working directory. The program can ignore the suggested
output path. Standard output and arguments after `--` are unchanged.

For PDF and slide output without TeX, download the `yulang-with-fonts` archive
for your platform from [Releases](https://github.com/momota1029/yulang/releases).
Extract the whole directory and keep `bin` and `share` together. The portable
archive includes the fonts used in the VS Code preview and their licenses.
The smaller CLI archive and command-line installers use separate fonts.
To select your own fonts, set `YUMARK_FONTS` to a directory containing
`latinmodern-math.otf`, `HaranoAjiMincho-Regular.otf` and `HaranoAjiGothic-Medium.otf`.
When unset, the CLI looks in `share/yulang/fonts` under the same installation
prefix as `bin/yulang`, then asks `kpsewhich` for any missing files.
See the [verification steps](notes/verification/yumark-latin-modern.md) (in Japanese).

For two columns and full-width figures or tables, see the
[journal example](examples/yumark_journal/README.md).
To produce editable LaTeX, select the writer in the
[LaTeX example](examples/yumark_latex/main.yu) and run the same CLI.

```sh
yulang examples/yumark_latex/main.yu -o paper.tex
pdflatex -no-shell-escape paper.tex
pdflatex -no-shell-escape paper.tex
```

The first line of the generated file identifies the engine. The Japanese
example uses XeLaTeX. See [supported elements and limits](examples/yumark_latex/README.md).

To build the website (playground and guide), see
[`web/docs/README.md`](web/docs/README.md).

## Repository layout

| Path | Contents |
|---|---|
| [`spec/`](spec/) | Language specification (Japanese) |
| [`lean/`](lean/) | Lean formalization of the inference core |
| [`crates/yu-syntax`](crates/yu-syntax/), [`crates/chasa-recover`](crates/chasa-recover/) | Parser |
| [`crates/yu-core`](crates/yu-core/) | Type inference, VM, standard prelude, and the `yulang` CLI |
| [`apps/yu-playground`](apps/yu-playground/) | WebAssembly entry point for the playground |
| [`web/`](web/) | Website: playground and guide |
| [`examples/`](examples/) | Example programs |
| [`syntax-reference/`](syntax-reference/) | Syntax reference (English and Japanese) |
| [`notes/`](notes/) | Design notes and verification records |

Development happens on `main`, and the website is rebuilt from it.

## License

Licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.
