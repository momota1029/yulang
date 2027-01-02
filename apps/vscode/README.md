# Yuami and Yumark for Visual Studio Code

Open a trusted folder containing a `.yu` or `.tex` manuscript. The bundled `yuami-lsp` provides
diagnostics, semantic highlighting, hover, completion, definitions and references.
Install the [Marketplace pre-release](https://marketplace.visualstudio.com/items?itemName=momota1029.yulang-yumark)
on your **extension host**. A local Windows window uses the Windows package. A window connected
to WSL uses the Linux package in WSL. The installed extension includes the
native typesetter, Latin Modern Math and Harano Aji. No runtime TeX or Rust setup is required.

## Work with LaTeX in 0.3.30

[Get the VSIX for your extension host](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.29).
For TeX input, install [Fuzukue 3 preview.14 or later](https://github.com/momota1029/fuzukue/releases/tag/v3.0.0-preview.14)
on that host as well. The extension finds its bundled `fuzukue-v3-server`
in the default installation directory. Set `yumark.sync.serverPath` to the
absolute executable path for a custom installation. Keep the fonts and
companion binaries in their original locations. No running Fuzukue window
or account is needed. Standalone Yumark preview uses only the VSIX.

### Preview directly from TeX

1. Open the folder that contains the parent, all chapters and local styles.
   Select the parent `.tex` and click **Open Live Preview** in the editor title.
   A chapter can also find a unique parent in the same or a higher directory.
2. Edit a sentence in a chapter. Unsaved text appears on the page.
   **Yumark: Show Cursor in Preview** locates the cursor. Saving follows
   it unless `yumark.preview.followOnSave` is false. Click a word on the
   page to open its source. Navigation inside an expanded macro can land on
   the nearest literal text. Use Alt+click on a link to reach the source.
   With a server that reports input locations, place the cursor on an
   active `\input`, `\include` or `\subfile` to jump to the first mapped
   word in that occurrence. Clicking the word returns to the included file.
3. **Export PDF** proposes `name.yumark.pdf`. Preview alone creates no project
   files. The PDF is typeset by Yumark. LaTeX packages are interpreted only
   where supported. The footer reports deferred blocks, unconverted math
   and TeX commands left in the text when the server provides those counts.

### Keep two editable files

Save the manuscript and click **同期** in the status bar or editor title.
The first sync creates `name.yu` next to `name.tex` and opens it alongside the
original. Keep `name.yu.map.json`, generated files and attachments with it.
For a diff, run **TeX ↔ Yumark の同期差分を確認**. Resolve overlapping edits
passage by passage. An unverified change or an unsaved input stops the write.
Replaced originals are kept under `Fuzukue-backups/`.

- `yumark.sync.follow` defaults to `update`. External edits to a paired TeX
  manuscript, including saved changes from a Git pull, flow into Yumark.
  Your saved Yumark edits stay pending until you sync. Use `notify` for
  notifications only or `off` to stop following external changes.
- `yumark.sync.onSave` defaults to false. Turn it on for two-way sync on
  save of an existing pair. It never creates a new pair on save.
- Sync operates on local files. You decide which changes to commit or share.
  [Workflow and limits](https://github.com/momota1029/fuzukue/blob/main/docs/tex-sync.md)

## New in 0.3.30

The bundled typesetter preserves explicit word spaces after displayed
equations and keeps subscripts and superscripts attached to grouped
parentheses. For an AMS article, use `amsfonts=false` to keep the standard
LaTeX wide accents.

To look up a method by its receiver, try
[`list.map`](https://yuami.momota.pw/reference/?q=list.map) and
[`result.map`](https://yuami.momota.pw/reference/?q=result.map).
For an offline copy, install the matching CLI and run
`yuami doc --std -o doc/std.html` in a terminal.

## New in 0.3.29

The bundled language server marks the `$` in `$count` and the `&` in
`&count` separately from the name. Themes can style those prefixes with
the `sigil` token while keeping the variable or parameter color for
`count`. Methods, fields, and string escapes also have distinct tokens.

## New in 0.3.28

Use `\table(spread=80)[l,l,l]` to fill 80% of the line by changing
the space between columns. The font size stays the same. The LaTeX
exporter writes `tabular*`. In a Japanese appendix,
`\appendix(heading_only=true, "ja")` keeps the prefix in the heading
while references and lemmas use A and A.1.

Run XeLaTeX for LaTeX exported from `xearticle`, even for English text.
Choose `article` for pdfLaTeX. Built-in PDF preview requires no TeX installation.

For matching imports and synchronization, update Fuzukue to v3 preview.28
or later on the extension host.

## New in 0.3.27

Set a whole expression in sans serif with `sans(x_i+y)`. In
`sans(x_i+cal(P))`, the subscript inherits the surrounding style and
`cal(P)` keeps its calligraphic face. The exported LaTeX reads
`\mathsf{x_{i} + \mathcal{P}}`. A literal name such as `sans(Cov)`
still works. The PDF renderer also follows paragraphs that continue
after a deferred figure or table when using a reference layout.

Use Fuzukue v3 preview.27 or later for the corresponding TeX import
and synchronization fixes. Update the extension and the synchronization
server on the machine that opens the project.

## New in 0.3.26

The bundled typesetter keeps Computer Modern as the default face in
AMS articles with accented text. Use `amsart(manuscript::get(), lmodern=true)`
to request Latin Modern. In AMS math, `f:X` and `f colon X` preserve the
distinct spacing of `:` and `\colon` when exporting LaTeX.

For a Yumark file using `amsart`, set `layout="yumark"` to use Yumark's
line and page breaking. The default AMS layout also improves line breaks
in nested formulas, theorem headings and bibliographies. The preview and
TeX export preserve math in reference titles and repeated author credits.

## New in 0.3.25

### Find the corresponding passage

With Fuzukue v3 preview.26 or a build that supports `--tex-sync --positions`,
save and sync the manuscript first. Right-click a word or formula in the
editor and choose **TeX ↔ Yumark の対応箇所へ移動**. The same command is in the
Command Palette. It returns to the actual chapter file, including sections
read with `\input`. For a mapped macro it selects the corresponding command.
The command reads the saved files without building a PDF or applying changes.
If either side has changed, save and sync again before navigating.

Portable builds also include the 5 pt and 6 pt Latin Modern Roman faces
used for small type in the Fuzukue preview.

## New in 0.3.24

Japanese articles keep the class layout when a page has running heads.
With Fuzukue v3 preview.25 or later, importing a preamble that sets
`\setlength{\headheight}{14pt}` produces `headheight=14` in `jsarticle`.
The preview uses the same line count and header height as the class.

## New in 0.3.23

Open the [two-curve example](https://github.com/momota1029/yuami/blob/v0.2.0-preview.22/examples/yumark_graphics/comparison.yu)
and change the first coefficient from `-2.0` to `-3.0`. The blue peak narrows.
The axes extend from −2.4 to 2.4. To draw just the central part of the
blue curve on the same axes, change its `graph_on(frame, -2, 2, 100, …)`
to `graph_on(frame, -1, 1, 100, …)`. Use `graph` for the full axis.
Changing a legend entry adjusts its box while keeping the data rectangle fixed.
The live preview draws rotated labels and clears the whole old label after an edit.
Drag a blue arrow button to reposition an editable slide panel.

For an imported plot, use **Sync** to send supported edits back to the
coauthor's original TeX. This requires a Fuzukue server with framed plot import.
Standalone LaTeX export draws the evaluated paths in TikZ.

## New in 0.3.21

The bundled renderer understands inset frame titles, rules and rounded panels
from Fuzukue v3 preview.24. In Beamer documents, a vertical space before
a group of columns moves the whole group. Space inside a column stays local.
The exported TeX keeps a single editable title for single-line frame headings.

## New in 0.3.20

If a coauthor adds a missing figure, listing or input file in a new folder,
the extension now notices the folder and checks the manuscript again.
For the new import options, use Fuzukue v3 preview.22 or later on the
extension host. In a shared chapter, write `% !TeX root = ../en/paper.tex`
at the top to choose the edition for preview and reference numbers.
The parent must include the chapter. Keep both inside the open folder.

Yumark can export fenced listings as editable LaTeX, retain break points
between inline code fragments and order a numeric bibliography with
`\bibtex("abbrv", references)`. Keep the matching typesetter on all devices
that open a newly converted manuscript.

## New in 0.3.19

The preview includes Latin Modern Mono for inline code. In an AMS article,
named sizes follow the document's base size. With an 11pt body,
`\small[Example]` prints at 10pt. The same size command survives LaTeX export.

Use `\section_title(toc=true)[Preface]` for a starred heading with an
explicit contents entry. To edit a short contents title independently,
use `\section_title(toc_title="Guide")[A reader's guide]`. A literal colon
at the end of a line immediately after a command needs a separator, as in
`\bib_at("paper", "Introduction");:`. The colon then prints as punctuation.

## New in 0.3.15

The preview supports editable callouts, balanced columns, numbered algorithms,
running slide titles and flow diagrams. Use `\multicols(2){…}` in a manuscript
that imports `std::mark::print`. The LaTeX export keeps the column environment
and the text area of a standard article.

[Download the matching VSIX or CLI](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.13)
for your extension host.

## New in 0.3.14

With `std::mark::js`, use `\minipages(widths=(0.46, 0.47), divider=true){Left}{Right}`
for two text blocks and `\hrule()` for a rule as wide as the current column.
Tables can share the remaining width between `X` columns and keep stacked
lines together in a cell. The PDF preview also covers more subscript letters
in ordinary text.

[Download the matching VSIX or CLI](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.12)
for your extension host.

## New in 0.3.13

The preview and PDF export now adjust space around headings, theorems and
displays as an AMS article flows across pages. A nonbreaking space keeps
the width of a normal word space in the current font. With
`use std::mark::print::*` you can also write `A\thinspace()B` for a
narrow fixed space or `\qquad()` for a two-em gap.

A PDF link such as `\slide_link("result")[See the result]` points to
the first stage of the slide marked `\slide_label("result")`.

Choose the matching [VSIX or portable CLI](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.9)
for your platform.

## New in 0.3.12

Edit an [AMS article with a diagram](https://github.com/momota1029/yuami/blob/v0.2.0-preview.8/notes/verification/yumark-ams-sections-figures.yu).
Change the title, a theorem or a diagram label and check the live preview.
The editor recalculates the running heads, numbering and connector positions.
The default `amsart` layout numbers equations continuously on the left.
Set `equations="section"` or `tags="right"` to follow a different convention.

## New in 0.3.11

Preview and export figures in articles and presentations. Keep each PNG, JPEG
or single-page PDF next to the parent manuscript. The editor reads the aspect
ratio before laying out an in-flow figure. Replace an image under the same
name to refresh it. The preview renders PDF figures as bitmaps while the
export keeps the original PDF page. If a figure is missing, restore it and
retry **Export PDF**. Each image is limited to 16 MiB and the complete PDF
export accepts up to 64 MiB of input images. Save the output under a different
name from any input figure.

## New in 0.3.9

The release packages include STIX Two Math for `scr(A)`, additional Latin
Modern sizes, and Japanese and slide faces for imported manuscripts. The
portable CLI uses the same fonts. Keep its `bin` and `share` folders together.

## New in 0.3.7

Write a slide with `\block[Identity]{...}` or `\alertblock[Warning]{...}` in
the Beamer theme. Preview it in Canvas and export the same source with
the [matching CLI](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.6).
The release includes a complete slide to try, plus packages for both Mac
architectures, Windows and Linux.

## New in 0.3.6

Save a program that imports a library and run it with the matching
[Yuami CLI](https://github.com/momota1029/yuami/releases/tag/v0.2.0-preview.5)
on the same machine. The language server can prepare checked instructions
for the CLI, including calls to [statistics methods](https://github.com/momota1029/yuami/tree/v0.2.0-preview.5/examples/stats).
For a WSL window, run the Linux CLI in that WSL environment.

The two tools share a per-user cache containing saved source text.
Unsaved edits stay in the language server session. Set `YUAMI_CACHE=off`
in the environment of both tools before launch to opt out.
See [cache locations and limits](https://github.com/momota1029/yuami/blob/v0.2.0-preview.5/README.md#run-a-saved-program-again).

## New in 0.3.5

Type directly on the page. The caret follows the typeset lines, Japanese
composition appears on the canvas and the text reflows as you type. Move
into a mapped equation to edit its spelling in place. Press Escape to leave
the equation. The spelling stays out of the exported PDF.

## New in 0.3.4

Open [the slide example](https://github.com/momota1029/yuami/tree/main/examples/yumark_slides)
and run **Yumark: Open Live Preview**. Turn on **Edit pages**, click the text
to change a sentence or drag a placement handle to move the diagram.
You can review each change in the source editor before saving.

## New in 0.3.3

Try the [drawing example](https://github.com/momota1029/yuami/blob/main/examples/yumark_graphics/main.yu).
Open the live preview and change `my frequency = 4` to `3`. The same function
draws the petals and plots the wave. Hover over `show` in `(i*15).show` to
see the result and receiver types, or delete `show` and request completion
after the dot.

**Updating an existing manuscript** — Import the modules your paper uses.
Theorems and proofs now need `use std::mark::ams::theorem::*`. Tables move to
`use std::mark::table::*` and citations to `use std::mark::bibliography::*`.
If you imported `table` explicitly from `jlreq`, remove that name from the
import. See the [migration examples](https://github.com/momota1029/yuami/tree/main/examples/yumark_packages).

## Moving from the 0.2.0 or 0.3.0 VSIX

Starting with 0.3.1 the extension ID is `momota1029.yulang-yumark` and the
VS Code language ID is `yulang-yumark`. Files keep the `.yu` extension.
[MaxXing's YuLang](https://marketplace.visualstudio.com/items?itemName=MaxXing.yulang)
uses `yulang` for a different language with the same file extension.

1. In the extension host that opens your project, uninstall the old
   `momota1029.yulang` and reload the window. The new ID installs separately,
   and both versions register the same preview commands.
2. Install the pre-release of `momota1029.yulang-yumark`. Open a `.yu`
   file and check that the status bar shows **Yuami and Yumark**.
3. In settings for this project, move the editor options you used for
   Yuami from `[yulang]` to `[yulang-yumark]`. Update any `files.associations`
   or `editorLangId` conditions you added for this language. Keep settings
   intended for MaxXing's extension under `yulang`.

If both languages are installed, set the association in the project's
`.vscode/settings.json`. Merge these keys into your existing settings.
The tab size below is an example.

```json
{
  "files.associations": { "*.yu": "yulang-yumark" },
  "[yulang-yumark]": { "editor.tabSize": 4 }
}
```

To roll back across the rename, uninstall `momota1029.yulang-yumark`,
reload, install the old VSIX and restore your previous settings.

## Live typesetting

1. Open the parent file, for example
   [main.yu](https://github.com/momota1029/yuami/tree/main/examples/yumark_article)
   with its sibling chapters. Use the preview icon or **Yumark: Open Live Preview**.
   This runs the manuscript locally. Only open trusted projects.
2. Edit a paragraph in `introduction.yu` without saving. The canvas updates from
   the open buffers. Scroll with the wheel. Moving the caret keeps your place on
   the page. Use **Yumark: Show Cursor in Preview** to jump to the caret on demand.
   The − and + controls zoom the page.
3. Drag across printed text and copy it with Ctrl+C (⌘C on macOS). Mathematical
   symbols copy in drawing order, so fractions and scripts may lose their layout.
   Click a mapped character to select its source. Click a reference to go to its
   target on paper, or Alt+click it to edit the source. Generated decorations
   can have no source position.
4. Type an undefined command in the paragraph. The last good pages remain visible
   while the footer reports the error. Undo to recover.
5. **Yumark: Export PDF** or the PDF button saves the latest successful revision
   after choosing a file. Live updates use drawing commands and cached glyphs.
   PDF generation runs only on request and is disabled during edits and errors.
   The PDF embeds font subsets and Unicode mappings for text selection and search.

In **Edit pages**, click a printed character to place the caret. Use the arrow
keys to move and Shift+Arrow to select. Enter inserts a newline. After a short
pause the extension applies your typing to the open VS Code document. IME
preedit stays local until you commit it. Use Undo in the source editor to
revert a change. If the source changes during input, copy any unsent text from
the recovery field and press Escape. Alt+click to open the source of generated
content that has no editable text on the page.

Drag a slide placement by its handle to change literal `\place` coordinates.
Computed positions stay in the source. Each move is a single edit.

One preview can be open at a time. Opening another parent replaces it. The preview
loads sibling UTF-8 files ending in `.yu`, `.bib`, `.toml`, `.txt` or `.csv`.
Keep chapters and resources beside the parent. New files need a path on disk.
The preview provides in-memory resources, arguments and captured output.
Ambient file operations, network and clock effects are unavailable. Builds
and PDF exports time out after three minutes. Other engine requests time out
after 30 seconds. Reopen the preview to restart it.

## Try a mathematical paper

Open [the lattice path paper](https://github.com/momota1029/yuami/tree/main/examples/yumark_paths)
with all three files in the same folder. Preview `main.yu` and edit the two pairs
of columns in `census.yu` or the bibliography in `refs.bib`. Export a PDF from
the preview to include unsaved edits. To upgrade or roll back a manually installed
preview, install the matching VSIX from the desired release and reload the window.

## Debug a Yuami script

The extension built from this source includes `yuami-dap`. In a trusted folder,
save a `.yu` script, set a breakpoint next to an executable statement and press
F5. Choose **Yuami** if prompted. Use F11 to step into a call, F10 to step
over it and Shift+F11 to return to the caller. Expand a list, tuple, record, struct
or variant in **Variables**. To keep a value in view as you step, enter its
variable name in **Watch**. You can also inspect a name in the Debug Console.

This preview runs saved scripts supported by the register machine. Breakpoints
apply to the entry file. The preview host provides arguments and console output.
Runtime file, network and clock operations are unavailable. See the
[debug adapter guide](https://github.com/momota1029/yuami/blob/main/apps/yulang-dap/README.md)
for a walkthrough and launch settings.

## Development

From the repository root, use a stable Rust toolchain, Node.js 22 and npm.
Set `YUMARK_FONTS` to a directory containing `latinmodern-math.otf`,
`HaranoAjiMincho-Regular.otf` and `HaranoAjiGothic-Medium.otf`.
Without that variable the build locates the files with `kpsewhich`.

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --bin wasm-bindgen --version '=0.2.130' --locked
npm ci --prefix apps/vscode
npm --prefix apps/vscode run build
npm --prefix apps/vscode test
code --extensionDevelopmentPath="$PWD/apps/vscode" examples/yumark_article
npm --prefix apps/vscode run package
```

The tests run the native session against the article and check source positions,
page patches, link destinations, diagnostics, recovery, host restrictions and PDF
exports. The build writes platform-specific packages to `apps/vscode`. Set
`CARGO_BUILD_TARGET` when cross-compiling with a suitable Rust target and linker.
Run the integration tests on a host matching the built binaries.

To exercise the bundled webview with a native preview engine, install the
Playground test dependencies with `npm ci --prefix web/playground` and run
`CHROMIUM=/path/to/chromium node apps/vscode/test/paper-browser.mjs` with
Node.js 22.15 or later. It runs in an isolated Chromium profile with a mock
VS Code document.
