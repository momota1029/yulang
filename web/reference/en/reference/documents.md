# Typesetting documents with Yumark

Yumark is a markup language for combining prose, equations, and figures with the results of Yulang calculations.
A single `.yu` file can hold both the manuscript and the code that produces HTML or PDF.

Tutorial · [Make an illustrated PDF of a bike ride](./first-document.md).
[Three rooms, twelve echoes](./first-chart.md) places a chart of averages beside a scatter plot.

## Read a manuscript with `...` and `manuscript::get()`

Put `...` on a line of its own with no indentation.
Everything after that line belongs to the manuscript.
Use `manuscript::get()` to retrieve it and `.render` to render it in the chosen format.
Save this example as `main.yu` and run [`yulang run main.yu`](./cli.md).
It prints HTML to standard output and requires no typesetting fonts.

```yulang
use std::mark::format::*
use std::mark::html::*

my count n = (n * n).show
say: (html {tag:0,}).render manuscript::get()

...

There are \count(3) dots.

2 < 3
```

```text
<p>There are 9 dots.</p><p>2 &lt; 3</p>
```

The command `\count(3)` calls the Yulang function `count`.
The blank line separates two paragraphs, each enclosed in `<p>` tags.
The HTML renderer escapes `<` as `&lt;`.
Run `yulang run main.yu > note.html` to save the HTML to a file.

Put the output code before `...`.
Retrieving the manuscript alone produces no output, and a second `...` in the manuscript does not switch back to code.
The delimiter `---` marks a [documentation comment](./syntax.md).

## Embed calculations in `'[ ]` and `'{ }`

`'[text]` creates an inline document.
`'{text}` creates a block document that can contain several paragraphs.
Both are **document values**, functions that take a renderer as their argument.
Each render evaluates the embedded expressions.

```yulang
use std::mark::format::*
use std::mark::html::*

my answer() =
    say "Computing"
    (3 * 3).show
my label = '[The answer is \answer().]
my web = html {tag:0,}

say "Ready"
say: label web
say: label web
```

```text
Ready
Computing
The answer is 9.
Computing
The answer is 9.
```

Calling `label web` twice runs `answer()` twice.
To calculate the answer once, bind it with `my result = answer()` before creating the document and use `\result;` in the text.
The `;` separates the name from the text that follows.

`\f(x)` passes a Yulang argument to `f`, `\f[title]` passes an inline document, and `\f{body}` passes a block document.
A space in `\f (x)` leaves `(x)` in the text.
See the [Yumark specification (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/yumark.md) for ways to combine argument forms.

## Typeset equations and figures with `write_article` and `drawing`

In the [Yumark browser editor](https://yulang.momota.pw/yumark/), replace the contents of `main.yu` with this manuscript.
To make a PDF locally, save the same source as `dots.yu`.
Changing `n` from 3 to 4 changes the count in the text from 9 to 16 and draws four rows of four dots.

```yulang-fragment
use std::mark::format::*
use std::mark::article::*
use std::mark::drawing::*

my n = 3
my count = (n * n).show
my dots = drawing 8000 8000:
    for y in 0..<n:
        for x in 0..<n:
            fill ink(0, 105, 116): circle(pt(1000+2000*x, 1000+2000*y), 500)

write_article manuscript::get()

...

# Dots in a square

With $n$ dots on each side, the total is \count;.

$$ N = n^2 $$

\dots;
```

In `# Dots in a square`, the `#` marks a heading.
Heading titles are plain text.
The inline formula `$n$` prints the mathematical symbol, while `\count;` inserts a computed value.
The equation `$$ N = n^2 $$` appears on its own line.

`drawing` takes a width, a height, and the code that draws the figure.
The origin is at the top left, with `x` increasing to the right and `y` increasing downward.
A thousand units equal 1 em at the current font size, so the figure measures 8 em on each side.
Put `\dots;` in a paragraph of its own, separated by blank lines.
Even a period in the same paragraph requires an inline renderer for the figure.
See the [drawing examples](https://github.com/momota1029/yulang/tree/main/examples/yumark_graphics) for curves and arrows.

## Export a PDF from the preview or with `yulang run -o`

In the browser, turn on **Edit on page** to type directly on the typeset page.
Select **PDF** to export the current manuscript.

Local output requires a build of `yulang` with PDF support and the typesetting fonts.
To build from source, run `cargo build --locked -p yu-core --features syntax,pdf --bin yulang` from the repository root and use `target/debug/yulang`.
Run either command in the directory containing `dots.yu`.

```sh
yulang run dots.yu
yulang run dots.yu -o paper.pdf
```

With the first command, `write_article` creates `dots.pdf` next to the source.
The second writes `paper.pdf` in the working directory.
If `-o` follows `--`, the script receives it as an argument.

When unpacking the `yulang-with-fonts` archive, keep `bin` and `share` together.
To supply the fonts separately, set the `YUMARK_FONTS` environment variable to a directory containing these three files.

- `latinmodern-math.otf`
- `HaranoAjiMincho-Regular.otf`
- `HaranoAjiGothic-Medium.otf`

If `YUMARK_FONTS` is unset, the CLI looks in `share/yulang/fonts` under the installation directory and asks `kpsewhich` for any missing files.
If the CLI reports `PDF support is unavailable`, switch to a build with PDF support.

## Choose an output format for notes, LaTeX, or slides

The function called in the manuscript chooses the output format.
Passing `-o paper.tex` to a program that calls `write_article` does not switch the output to LaTeX.

| Output | Import alongside `std::mark::format::*` | Writer call |
| --- | --- | --- |
| [Research notes](https://github.com/momota1029/yulang/blob/main/examples/yumark_notes/quickstart.yu) | `std::mark::notes::*` | `write_notes {} manuscript::get()` |
| [Editable LaTeX](https://github.com/momota1029/yulang/blob/main/examples/yumark_latex/main.yu) | `std::mark::latex::*` | `write_latex manuscript::get()` |
| [Presentation slides](https://github.com/momota1029/yulang/blob/main/examples/yumark_slides/main.yu) | `std::mark::slides::*` | `write_presentation manuscript::get()` |

Each `\slide[title]{body}` creates one slide.
The `write_presentation` function uses the output extension to choose the format.
Use `.pdf` for PDF, `.pptx` for PowerPoint, or `.tex` for LaTeX Beamer.
See [Video](./video.md) to add timing and audio to a typeset page.
