# Yumark document grammar

## 1. Authority and scope

Sections 1 to 9 specify the `syntax-v0` Yumark grammar inside a doc-comment
declaration. The Authoritative
`notes/design/2026-09-01-doc-comment-yumark-addendum.md`,
`notes/design/oracles/2026-09-01-yumark-draft.md`, and later explicit
amendments govern it. [Doc-comment declaration](doc-comment-declaration.md)
specifies the envelope and Statement dispatch. Rendering, macro expansion,
and document-attachment semantics are outside scope.

The addendum covers executable quotations and manuscript tails.

## 2. Block grammar

```text
YumarkDocument := YumarkBlock*
YumarkBlock := BlankLine | Section | List | Quote | CodeFence
             | Paragraph | Command | My | Use | IfChain
```

A section heading begins with a line-start run of `#`. An implicit section
owns blocks until the next section boundary at the same or higher level. An
explicit section has a terminal `:`, requires a strictly deeper body, and may
have its corresponding section close.

A list item owns its marker and one `YmListItemBody`; a sibling marker, dedent,
or parent boundary ends that body. Quotes have prefix and explicit fenced
forms; depth and opener column determine an explicit close. Blank lines remain
`YmBlankLine` nodes. Consecutive ordinary text lines form a `YmParagraph`.

## 3. Inline grammar

```text
YumarkInline := Text | Group | Link | Image | Apply | Reference
              | Emphasis | Strong
```

`[...]` is an inline group, `[label](destination)` is a link, and
`![label](destination)` is an image. `*...*` and `**...**` are emphasis and
strong, selected longest-first. Inline apply and reference forms may own
document or Yuami arguments. Line-doc mode disables block starters and ends
at the first physical newline.

## 4. Raw fences

A triple-backtick opener produces `YmCodeFence` with marker, info, opening
newline, raw text, and a recovered close. Neither Yumark inline grammar nor
Yuami grammar runs in a raw body. Only an exact triple backtick at the opener
column closes the fence.

A fence whose first info atom is exactly `yuami` or the legacy name `yulang`
selects the same language. Convergence of that body into the
canonical Yuami adapter is deferred to gate O6; Gate 6 does not fabricate
body facts.

## 5. Commands, `do`, `\if`, `\my`, and `\use`

A general command begins with backslash and a name, then may own Yuami and
document arguments in source order. An immediate document argument, `do`, a
local body, or a document/body after Yuami arguments determines its promotion
form. A local body is a braced or strictly indented document. A `do` capture is
an `YmDoCapture` child of its initiating command and owns later sibling blocks
in source order.

`\if` produces an `YmIfChain` containing `YmIf`, zero or more `YmElsif`, and
an optional `YmElse`. A condition is canonical Yuami inside
`YmIfCondition` or `YmElsifCondition`. Each branch body is a local Yumark
document; an inner body does not consume the branch boundary.

`\my` has a bare or parenthesized head. Its head is a canonical `Pattern`
inside `YmMyBindingHead`. Its one body is an inline expression, indented
expression, braced document, or indented document. `\use` has a parenthesized
form or a semicolon-terminated bare form and owns a canonical `UseTree`.

## 6. Embedded Yuami ownership

Yumark places canonical Yuami only in these closed adapter homes.

| Yumark owner | canonical Yuami child |
| --- | --- |
| `YmYulangArgs` | command/reference call arguments |
| `YmInlineApplyArgs` | inline-apply arguments |
| `YmMyBindingHead` | `Pattern` |
| `YmMyExpressionBody` | `OperatorChain` |
| `YmUse` | `UseTree` |
| `YmIfCondition`, `YmElsifCondition` | condition `OperatorChain` |

Embedded Yuami never opens a new public `Root`, `Statement`, or declaration
dispatch. It is not active in a raw fence, `YmDocArg`, or plain text. The
Yumark wrapper owns each delimiter exactly once, and a canonical child does
not duplicate a missing close owned by its wrapper.

## 7. Source-order Rowan schema

`YmDoc` contains recovered blocks in source order. Principal direct-child
orders are:

| form | direct-child order |
| --- | --- |
| section | heading, implicit/explicit `YmDoc` body, optional section close |
| list item | marker, `YmListItemBody` |
| quote | opener/prefix, document, recovered close for explicit form only |
| raw fence | open marker, info, opening newline, raw text, recovered close |
| general command | head/arguments, optional `YmCommandBody`, optional `YmDoCapture` |
| `\my` | `YmMyBindingHead`, exactly one body form |
| `\use` | backslash/name, route, terminating semicolon for bare form |
| if chain | `YmIf`, `YmElsif`*, `YmElse`? |

The direct CST streams one iterative grammar. Section, list, quote, group,
body, and argument nesting use an explicit frame stack rather than Rust
recursion, so a Rust call-depth limit is not a language limit.

## 8. Recovery vocabulary

Recovery nodes remain generic `Missing` or `Error`. Typed identity is the pair
of `YumarkOwner` and `YumarkSlot`.

```text
YumarkOwner := DocComment | Section | List | ListItem | Quote | CodeFence
             | InlineGroup | InlineLink | InlineImage | InlineApply
             | InlineReference | Emphasis | Strong | Command | My | Use
             | DocArgument | DoCapture | IfChain | IfBranch | ElsifBranch
             | ElseBranch

YumarkSlot := Starter | Name | Head | Arguments | Condition | BodyIntroducer
            | Body | Destination | BranchPredecessor | ClosingDelimiter
            | SectionClose | QuoteForm | ExpressionBody | Route | Terminator
```

A missing delimiter is a zero-width `Missing`. A malformed raw run is a
non-empty `Error` up to the active frame's safe stop. Safe stops include a
newline, active close, block-doc close, quote boundary, list sibling or
dedent, fence close, command-body boundary, and EOF. One committed recovery
record produces one generic recovery node at the same range.

## 9. Example and composition

````yuami
---
# Section
- first
- second with **strong** and [link](target)
> quote
\note[document argument]
\if(condition){shown}\else{fallback}
```text
raw *not emphasis*
```
---
````

In prose and heading titles, `12--34` prints as “12–34” and `A---B` prints as
“A—B”. Single hyphens stay unchanged. Use inline code for two literal hyphens.
Math, code, strings, link targets, URLs and heading IDs retain the input characters.

The `YumarkDocument` rule in section 2 applies to the line and block forms
of a [doc-comment declaration](doc-comment-declaration.md). See also the
[syntax content model](../conventions/syntax-content-model.md) and
[recovery topology](../conventions/recovery-error-invalid-topology.md).

## Quoted document expressions

In expression position, `'[` opens an inline document and `'{` opens a
block document. The corresponding closer is `]` or `}`. A quote can
span lines. A missing closer is diagnosed at EOF. Delimiters inside a
command's Yuami arguments belong to the argument grammar. An unsupported
fenced block is diagnosed inside the document and its contents cannot
close the quotation. Type positions retain the row syntax `'[ask]`.

In block documents, blank lines separate paragraphs. A single line break
does not turn an embedded reference into a block command.

## Addendum for executable quotations and manuscript tails

The [executable document specification](../../../../spec/yumark.md) governs
block quotations and manuscript tails after `...`. Headings and list items
start at the beginning of a line after any spaces or tabs.

### Headings

```text
HeadingLine := Indent '#'+ (':' Name)? Space Title
```

`##:key Title` calls `heading 2 "key" "Title"`. The number of leading
`#` characters gives the depth. With `## Title`, the second argument is
the empty string. A colon requires a nonempty ID immediately after it.
`Name` runs to the next space or tab.
The title runs to the end of the line or the closing delimiter of the
quotation. Math and commands in the title remain plain text.

The standard `article` template numbers the first `#` and its first
`##` as `1` and `1.1`. If the first `#` leads directly to `###`, the
skipped level contributes a zero, giving `1.0.1`. Only headings with an
ID appear in the table of contents.

### List items

An item starts with `-` or one or more ASCII digits followed by `.`.
Both forms require an ASCII space after the marker.

```text
ListMarker := '- ' | [0-9]+ '. '
```

A line indented farther than the current item starts a child item if it
has a marker. Otherwise it continues the item. Any increase in indentation
suffices. A continuation keeps the preceding newline and drops the indentation.
Moving the marker back to an earlier indentation resumes that level.
Changing the marker kind at the same level starts a new list with its own
count. A blank line ends the entire list, including nested items.

Each item becomes an ordinary call to `list_item info body`. The author can
define `list_item` in the manuscript. The argument `body` is a suspended
inline document that can contain math and inline commands. The record
`info` has four fields.

| Field | Value |
| --- | --- |
| `depth` | Nesting depth, starting at 1 for the outermost items |
| `kind` | `"-"` for a bullet or `"."` for a numbered item |
| `number` | A count that increases by one among siblings, starting at the first decimal marker for numbered items or 1 for bullets |
| `first` | `true` only for the first outermost item |

In this excerpt, the continuation and the child item have the same indentation.

```yuami
3. Measure $x$.
  Record the unit.
  - Use metres for lengths.
1. Compare the readings.
```

The second line belongs to item 3. For the child item, `info` is
`{depth:2,kind:"-",number:1,first:false}`. The last item returns to the
parent level, so its `number` is 4 even though its marker reads `1.`.

### Indented documents and local definitions

In a block quotation or manuscript tail, a command
can take its final `{body}` argument after a line-ending `:`. Omit the braces
and indent the first line of the document farther than the command.
Its indentation sets the baseline and does not count as text.
Blank lines separate paragraphs.
The first nonblank line with less indentation belongs to the outer document.

Each form on the left takes `body` on the next line, indented.

| End of the command line | Form with braces |
| --- | --- |
| `[title]:f:` | `[title]:f{body}` |
| `\proof:` | `\proof{body}` |
| `\theorem(ref="odd"):` | `\theorem(ref="odd"){body}` |
| `\theorem:odd:` | `\theorem:odd{body}` |
| `\figure:plot[title]:` | `\figure:plot[title]{body}` |

At the top level of a manuscript tail, the last two examples declare the
reference values `odd` and `plot`, respectively. `\title: Name` passes a
document on the same line. `\ref:name` passes the string `"name"`.

In `\my d { … }` and `\my compare h { … }`, the braces enclose a block
quotation. Both definitions also accept an indented document starting on
the line after `\my d:` or `\my compare h:`. This excerpt draws the
document returned by `compare` twice.

```yuami
\my compare h:
    \my data = sample h;
    \summary(data).

\my d = compare 2;
\d

\d
```

`compare 2` returns a document that defers the call to `sample 2`.
Each paragraph containing only `\d` draws the document in the surrounding
format, so `sample 2` runs once per paragraph. A paragraph containing only
`\compare(2)` also draws the returned document in the surrounding format.

### Commands and references

```text
CommandLine   := Indent '\' Identifier ':' Horizontal+ BlockOnLine
NameArgument  := '\' Identifier ':' Identifier ';'?
PostfixCall   := '[' InlineDocument ']:' Identifier
                 ('[' InlineDocument ']' | '{' BlockDocument '}' | '(' CallArguments ')'
                 | IndentedArgument)
IndentedArgument := ':' Horizontal* LineBreak IndentedBlockDocument
```

A line beginning with `\author: Name` passes the rest of that line as
a nonempty block document. A space or tab
must follow the colon. The enclosing newline and closing delimiter remain
outside the command. In any position, `\ref:key;` passes the identifier as a
string. The semicolon terminates the name and may be omitted at a boundary.

In `[body]:f[key]` both arguments are suspended inline documents. The second
may also be a block document in braces or ordinary arguments in parentheses.
An unclosed second bracketed argument is diagnosed on its line.

Use `\footnote[See $ x_i $ in the original paper.]` for a footnote in prose.
`\footnote(number=7)[Note]` sets the number for this note only and leaves the
automatic counter unchanged. Each note follows its mark to the bottom of
the page or column. Its single paragraph can include emphasis, formulas,
references and links. Footnotes cannot be nested. TeX export preserves
`\footnote{…}` and `\footnote[7]{…}`.

`\need_lines(4)` asks the page builder to leave room for about four lines
at the start of the next block. With `\need_lines(exact=true, 4)` the block
starts a new page if it would have less room. TeX export uses `\needspace`
and `\Needspace` respectively. Use `fill=true` for `\Needspace*`. The count is
an integer from 1 through 1024. In one-sided Japanese classes the first page
after `\titlepage:` is numbered 1.

An AMS article can keep its Latin type, math and numbering while selecting
Japanese spacing with `amsart(size=11, japanese="uplatex", manuscript::get())`.
Use `"platex"` for the pLaTeX min/goth metrics or `"uplatex"` for the
upLaTeX horizontal metrics. Omitting the option keeps the existing automatic
font selection. TeX export records the requested engine on the first line.
Use dvipdfmx to turn the resulting DVI file into a PDF.

When a single display can use the margins, it normally leaves 1em on each side of the paper.
If using the right margin alone would force a line break, an unnumbered formula moves left by the minimum needed, up to 1em, to fit on one line at its original size.
Use `jsarticle(overfull="tex", manuscript::get())` to keep the left edge fixed and use the last em on the right if the formula fits on both left and right pages.
This setting also controls overfull lines in TeX paragraphs.
It leaves tables, framed displays, columns and `display_breaks="yumark"` unchanged.

In a Japanese paragraph, use `Arzelà\ja_dash;Ascoli` from `std::mark::print`
for an en dash with a Japanese advance of one full character.
TeX export keeps the literal `–` for upLaTeX. The usual `--` and `–`
between Latin words keep their Latin spacing and export as `--`.

In prose, `¼`, `½` and `¾` use Latin text metrics even in Japanese paragraphs.
For example, `3½ hours` keeps the number together and exports as
`3\textonehalf{} hours`. The other two fractions export as
`\textonequarter{}` and `\textthreequarters{}`.
To keep the Japanese metrics of literal fractions in upLaTeX, use
`\ja_quarter;`, `\ja_half;` and `\ja_three_quarters;`.
For example, `3\ja_half;.1` adds inter-script glue between the digit and
the fraction and exports as `3½.1`.

In jsclasses prose, the arrows `← ↑ → ↓ ↔ ↖ ↗ ↘ ↙ ⇐ ⇒ ⇔` use the Japanese font.
For example, `(a)⇒(b)` has inter-script spacing on each side of the full-width
arrow and exports as written. In math, `$ P => Q $` uses `\Rightarrow` and
`$ P implies Q $` uses `\implies`.

In AMS articles, `article` and the Japanese js classes, a literal `:` in math
is a relation. For example, `jsarticle` sets `$ f:X arrow.r Y $` as TeX's
`$f:X\to Y$`. Write `$ f colon X arrow.r Y $` for `\colon`.
It keeps 2mu on the left and 6mu on the right even in scripts.
In older manuscripts, change `:` to `colon` where the previous mapping
spacing is intended. The symbols `:=` and `=:` each remain a single atom.

In `$ X perp Y $`, `perp` is a relation like TeX's `\perp`. A literal `⊥`
has the same meaning. Use `bot` and `top` for the ordinary symbols `\bot`
and `\top`. The glyph in `$ a bot b $` has less space around it than the
one in `$ a perp b $`.

Write `$ P iff Q $` for `\iff`. The names `implies` and `impliedby` export
as `\implies` and `\impliedby`. Each adds 5mu on both sides of the
corresponding long double arrow. Use `arrow.l.r.double.long`,
`arrow.r.double.long` or `arrow.l.double.long` for the arrow alone.

Append `.not` to a long arrow name to overlay a slash without changing the width of the arrow.

| Direction | Single arrow | Double arrow |
| --- | --- | --- |
| Left | `arrow.l.long.not` | `arrow.l.double.long.not` |
| Right | `arrow.r.long.not` | `arrow.r.double.long.not` |
| Both | `arrow.l.r.long.not` | `arrow.l.r.double.long.not` |

`x arrow.r.long.not y` corresponds to `x\not\longrightarrow y` in TeX.
The short arrow `arrow.r.not` corresponds to `\nrightarrow`.

Inside an argument, `comma` prints a math comma. For example,
`inline(a comma b)` gives `inline` one expression and exports the comma
as `,`. Write `$ a,b $` as usual outside an argument. A quoted `","`
uses text punctuation.

Write `$ hash T $` for the number sign in `\#T`.
It uses the upright math font even in an italic theorem.
Quoted `"#"` keeps the surrounding text font.

Write `$ 1,2,dots $` or `$ a+dots+b $` to let the next symbol choose the height of the dots.
The second example uses centered dots before the plus sign.
TeX export preserves `\dots` so editing the next symbol in TeX also changes the result.
Use `dots.h` for `\ldots` and `dots.h.c` for `\cdots` to choose the height explicitly.

With `amsart(mathtools=true, manuscript::get())`, both `underbrace` and
`overbrace` leave 0.7ex between the expression and the brace and 0.5ex
outside it. The default is 3pt on each side. TeX export loads `mathtools`
when this option is enabled. For fixed-size parentheses, write
`$ big(paren.l) x+y big(paren.r) $`.
`Big(mid)` corresponds to `\Bigm|`, with relation spacing on both sides.
`Big(bar)` corresponds to `\Big|`. Both bars come in four sizes,
`big`, `Big`, `bigg` and `Bigg`.

In `lr(brace.l x brace.r)`, the braces scale with the enclosed expression.
Even when the braces enclose only `x`, the TeX output is `\left\{x\right\}`.
For fixed-height braces, use `fixed(brace.l x brace.r)`, which corresponds to `\{x\}` in TeX.

`lr(brace.l x middle(bar) P(x) brace.r)` corresponds to `\left\{x\middle|P(x)\right\}`.
Inside a paired `lr` expression, `middle(bar)` scales with the outer delimiters.
Use `thin` or another explicit space for padding. A pair can contain several
separators, as in `lr((a middle(bar) b middle(bar) c))`.

`lr((x))^(1 slash 2)` corresponds to `\left(x\right)^{1/2}`.
Scripts attach to the entire parenthesized expression even when the parentheses
fit at their natural height. In `(x)^2` the script attaches to the closing parenthesis.

In math, `a space b` leaves a word space in the text font, corresponding to
TeX's `a\ b`. The quoted space in `a " " b` is a text fragment and exports as `\text{ }`.

`x hspace(38mm) y` inserts a horizontal space of 38 mm and exports the space as `\hspace{38mm}`.
`hspace(-0.5em)` moves the rest of the formula 0.5 em to the left.
Specify a unit and use up to three decimal places.
The maximum absolute values are `350mm`, `1000pt` and `100em`.
For TeX import, use the unstarred `\hspace` with a number and a unit.

For norms, `|| x ||` corresponds to the ordinary symbols in `\|x\|`.
Use `fixed(|| x ||)` for the opening and closing delimiters in `\lVert x\rVert`.
Use `lr(|| x ||)` to scale both bars with the contents, as in `\left\|x\right\|`.
In `lr(|| x ||)_((d))` the subscript `(d)` attaches to the entire norm.
Existing `lr(|| x ||)` expressions also scale. Change them to `fixed(|| x ||)`
to keep the bars at text height.

In a TeX article, `lr(floor.l frac(x,p) floor.r)` scales the floor brackets
and leaves TeX's thin space before a following comma. Use
`fixed(floor.l frac(x,p) floor.r)` for ordinary brackets. In
`fixed((binom(n,k)))` only the outer parentheses stay at text height.

`op("arg min")` and `limits("ess sup")` put 3mu between words.
They export as `\operatorname{arg\,min}` and `\operatorname*{ess\,sup}`.
Separate words with a single ASCII space. Names containing digits or
punctuation are set as text.

`bin` sets an expression as a single binary operator.
`$ A bin(triangle.t) B $` adds space on both sides of the triangle and exports as `A \mathbin{\triangle} B`.
The expression can include its own spacing, as in `bin(negthin compose negthin)`.

Write `$ x bmod n $` for the binary operator in `x \bmod n`.
It has 5mu of space on each side, even in a subscript or superscript.
The named operator `op("mod")` exports as `\operatorname{mod}`.
In `std::mark::ams::math`, `pmod`, `pod` and `modulo` correspond to
`\pmod`, `\pod` and `\mod`. For example, write `$ a equiv b pmod(p^2) $`.
The square-bracket coefficient `brack(n,k)_q` exports as a
`\genfrac{[}{]}{0pt}{}{n}{k}` with a subscript.

Use `\bibtex("tjm", "refs.bib")` from `std::mark::bibliography` to sort cited
works by surname and initials, then year and title. This style keeps title
capitalization, gives the journal volume followed by the year in parentheses
and includes a book's series, volume, edition and place of publication.
TeX export includes the formatted list in `thebibliography`. It requires
no external bibliography style file.

`\enlarge_page(lines=2)` adds two lines to the text area on the current page.
`\enlarge_page(points=-3)` shortens it by three TeX points. Line counts follow
the body leading. TeX export writes `\enlargethispage{2\baselineskip}` and
`\enlargethispage{-3pt}` respectively. Set `compact=true` to shrink flexible
vertical space with the starred form. The native renderer applies these changes
to single-column text and limits extensions to the bottom margin.

`\graphic(width=80, "chart.png")` places a figure from the manuscript directory
within 80% of the column width. The native renderer accepts PNG, JPEG and
single-page PDF files. The `points` and `height` options take PDF points.
`\graphic(height_percent=84, "chart.pdf")` limits the height to 84% of the text area.
The limit follows changes to the paper size and margins. A positive
`height_percent` takes precedence over `height`. HTML uses the viewport height.
Figures retain their aspect ratio. Use `\figcaption(ref="chart"){Figure description}`
to add a caption.
English `article` and `xearticle(english=true, ...)` set captions at the body size,
as in “Figure 1: First plot” and “Table 1: Small sample”.
`\figcaption` and `\tablecaption` use separate counters throughout the document.
With Japanese classes, `ltjsarticle(captions="colon", manuscript::get())`
uses the body size and a colon after the figure or table number. The
default `captions="class"` uses smaller text and a full-width gap.
Use `\figcaption(numbered=false){Description}` to omit the number.

Japanese classes accept `left_head` and `right_head` for running headers.
Use `head_size="normal"` for body-sized text on both sides. The default
is `"small"`. To change one side, set `left_head_size` or `right_head_size`
to either value.

With `std::mark::print`, `\small[Note]` follows the document's base size.
Use `\fontsize(8.5)[Note]` for an explicit size in TeX points.
Wrapping a whole paragraph in `\fontsize(leading=11.0, 8.5)[Text]` also sets
the baseline distance to 11 points.

With `std::mark::beamer::theme`, use `\block[Definition]{Text}`,
`\alertblock[Warning]{Text}` and `\exampleblock[Example]{Text}` on slides.
Import `ink` from `std::mark::drawing` to define a rounded style once, for example
`my alertblock = rounded_block(ink(255,255,255), ink(130,40,20), ink(255,245,235))`.
Inside `\column(0.45){...}`, place `\centering()` on its own paragraph
to center subsequent drawings and text in that column.
Use `slide_font(japanese="mincho")` for Japanese Mincho or `slide_font(japanese="medium")` for a fixed medium Gothic weight. Latin text can still use bold.
Standard Beamer decks with `slide_font(japanese="ptex")` now export to upLaTeX,
including decks written in earlier versions. For `main.tex`, run
`uplatex main.tex` and then `dvipdfmx main.dvi`.
If a slide places a figure or text at absolute coordinates, check the first
line of the exported file for the engine to use.

`beamer(classic=true, font=slide_font(math="sansmath"), manuscript::get())`
follows standard Beamer. Latin variables use slanted sans serif, digits
and operator names use upright sans serif, and `upright(Q)` stays Roman.
With this setting, a slide of text and equations such as `\frame[Results]:`
exports as `\begin{frame}{Results}` with `equation*` for unnumbered displays.
Explicitly placed pictures and panels keep their positions.
Standard paper sizes select the corresponding class option. For instance,
a 128 × 96 mm slide uses `aspectratio=43`. A custom sheet with the same
ratio keeps its physical width and height through `\geometry`.
With `classic=true`, omitting `math` keeps the original serif math setting.

The same theme supports `\rect_at(0, 0, 160, 90, ink(240,240,240))` and
`\image_at(trim=crop(0.1,0,0,0), 8, 18, 72, 50, "figure.png")`.
Their dimensions give the left edge, top edge, width and height in millimetres.
The arguments of `crop` are the fractions to trim from the left, top, right and bottom.
In `\text_box(align="center", 8, 6, 72, 4, ink(0,0,0))[Title]`, the fourth dimension
is the font size in millimetres. Use `\speaker_notes{…}` for notes hidden on screen.

With `std::mark::ams::theorem` or a proof declared with `newproof` in `std::mark::js`,
`\proof(title="[First case]", upright=true):` sets just the heading upright.
LaTeX export preserves `\begin{proof}[\textup{[First case]}]`. The proof
environment supplies the final period. The body and later headings keep their styles.

In prose, `\textup[(UI)]` from `std::mark::print` sets only the enclosed text
upright, keeping its weight and font family. It exports as `\textup{(UI)}`.
Use `\textnormal[(UI)]` to reset the weight and family as well.

With `std::mark::ams::theorem`, start a proof with `\proof_heading[Proof for $x = 0$.]`
to use math or references in its heading. Write `\qed_here()` immediately after a
display to place the end-of-proof symbol on the display.
With `std::mark::bibliography`, `\bib_at("key", "p. 15")` adds a page to one citation
and `\bibliography_as(english_reference, books)` selects English formatting.
Use `\bib_note("key")[\section_sign;3$ frac(1,2) $.1]` to include a Latin
section sign and a formula in the same citation.
The `\section_sign;` command from `std::mark::print` exports as `\S`.
In Japanese prose a literal `§` keeps its Japanese spacing.
Use `\flushright:` or `\flushleft:` from `std::mark::print` to align indented paragraphs.
Use `\newline()` for a line break within a paragraph. Indented paragraphs separated
by a blank line stay in the same LaTeX environment.

Group manual `\bibitem` entries in `\reference_list("References"){…}` or
`\reference_section("参考文献"){…}`.
Write `A. Writer. \newblock()Title.` to keep a bibliography block boundary.
The preceding word space adds to the gap defined by the document class.
In an AMS article, `\reference_list(style="amsplain", widest="1", "References"):`
prints the label of `\bibitem("one", "1")` as `1.` in the list and keeps
`\citation("one")` as `[1]` in the text. Use `widest="99"` to reserve the
width of `99.`. Omitting `style` keeps the brackets in the list.

With `std::mark::js`, declare `my step = step_heading("Step", "proof")` and
write `\step:first[. Preparation.]Choose $ x $.` in the manuscript. The number
and title start the paragraph. Use `\number_ref:first;` to refer to the number.
The counter follows a Japanese caption such as `カード` with the usual Japanese–Latin spacing.
Latin captions such as `Step` take a word space. An explicit trailing space is preserved.
Place `\smallskip()`, `\medskip()` or `\bigskip()` between paragraphs to add space.

With `std::mark::js`, define a formula index entry with `my entry = formula_entry(limit=0.5)`.
In `\entry[Addition][$ x+y $][Part I]`, the expression moves to the next line
only if it exceeds half the line width.

In Japanese classes, use `\minipage:` to keep a full column-width block
together, for example a program with its explanation. The native PDF
can split a block taller than a page. TeX export retains a `minipage`
environment. Use `\minipage(width=0.91, frame=true):` to center a box with
an inner measure of 91% of the line width. An explicit `width` (0.02 to 1)
centers the box. The optional frame sits outside that measure.
Place two boxes side by side with
`\minipages(widths=(0.45, 0.5), divider=true){Left}{Right}`.
Use `- \term[$ F_i $] Family of maps` in a `\description:` list.
Items without a term still align with the other definitions.

At the start of a numbered or bulleted item, `\term` replaces the marker.
For example, `- \term[\strong[Q.]] Question` inside `\enumerate:` prints a bold
Q. without advancing the counter. TeX export writes `\item[\textbf{Q.}]`.
Labels can include math. Use `\term[]` for an item without a marker.

With `std::mark::print`, `\bookmarks(numbered=true, depth=3, open=2)`
includes numbered headings through depth 3 in the PDF outline and opens
the first two levels. Use a shorter outline title with
`\subsection_title(bookmark=2, bookmark_title="Plan")[A research plan]`.
For recurring unnumbered headings in Japanese classes, declare
`my topichead = heading_style(above=1.6, below=0.5, keep=4, "topichead")`
before the manuscript and use `\topichead(level=2, ref="topic:a")[Scope]`.
The two skips are in ex. The requested space is in lines. TeX export
defines the shared heading style once.

Put `\bookmark("Reading guide")` just before the destination to add a PDF
outline entry without a printed heading. Set the level with
`\bookmark(level=2, "Implementation notes")`. Entries at one paragraph
keep their source order. In Japanese classes, numbered `\paragraph_title`
and `\subparagraph_title` headings follow the outline depth at levels 4 and 5.
The first sentence still starts beside a run-in title when a label or
body font declaration separates the two in the source.

To continue the numbering of an excerpt, put `\set_counter("section", 3)`
before the next `#` heading. That section starts at 4.
`\add_counter("section", -1)` decrements the current value. Supported
counters are `part`, `chapter`, `section`, `subsection`, `subsubsection`,
`equation`, `figure`, and `table`. Stepping a parent heading resets its
subordinate levels.
For example, after `\set_counter("figure", 25)` the next figure is 26.
Specify `chapter=true` on the caption for chapter-local numbering.

Use `First line\newline()Second line` to force a break within a paragraph.
TeX export writes `\newline` for this marker. You can still wrap long
source lines independently.

Declare `my codecaption = listing_caption("Listing")` before the manuscript
to attach a caption to a fenced listing. Only captioned programs advance
the counter referenced by `\number_ref:price;`. Set the first line number
independently. Dollar signs and backslashes in the program remain literal.
After `first=12`, add `numbers=tiny` for smaller line numbers, `sep=5pt`
for the gap after a number, or `indent=2em` for the left margin.
Use `frame=single` for all four sides. For a program in two parts, use
`frame=tlr` on the first part and `frame=blr` on the second to omit the
horizontal rule between them. When nesting a fence, indent the code along
with the fence. Program spaces and tabs start inside that indentation.
To hide blank lines in print, add `emptylines=0` to the fence. Use
`emptylines=1` to show at most one consecutive blank line. With
`emptylines=*1` hidden lines still count toward the original line numbers.
The editable program and its TeX export retain all the blank lines.

````text
\codecaption(ref="price"):
    A price string

```listing python first=12
price = "$7"
```
````

### Formulas and comments

Type `$ cal(F) subset.eq bb(R), alpha * x^* $` to enter symbols by name.
In math, `*` denotes an operator and `"*"` quotes the character.
`mathcal(F)` and `mathbb(R)` are aliases for `cal(F)` and `bb(R)`.
Use `bold(X)` for an upright bold variable and `bold(italic(X))` for a
bold italic one. Greek forms include `bold(Gamma)` and `bold(theta.alt)`.
Use `upright(Sep)` for upright math letters and digits (`\mathrm{Sep}` in TeX).
The word is an ordinary math atom, even in `upright(sin)`. Use `"Sep"` for text
and `op("Sep")` for an operator with operator spacing.
Use `sans(Cov)` for a word or `sans(x_i+y)` for an expression. In
`sans(x_i+frac(y,2)+cal(P))` the subscript `i` and denominator `2` also
use the sans serif face. The inner `cal(P)` keeps its own alphabet.
`mathsf` is an alias for `sans`.
`root(3,x)` takes the index first and the radicand second.

```text
GroupedDisplayStart := Indent '$$:' Identifier? Horizontal* Newline
```

In executable documents, `$$:step` on its own opening line groups the
following derivation as one reference target. The identifier is optional.
Spaces and tabs may surround the header. The ordinary `$$` closes the
display. Row labels are invalid even in an anonymous group. With other
content on the opening line, the colon remains part of the formula.

In executable text and math, `//` starts a line comment at the start of a
line or after whitespace. Block comments delimited by `/*` and `*/` may
nest and must close. A comment-only line disappears with its indentation
and newline. A trailing comment on a content line leaves the newline.
Math strings and plain heading titles keep literal comment markers.

```text
Cases       := 'cases(' CaseRow (',' CaseRow)* ','? ')'
CaseRow     := Cell ('&' Cell)?
Matrix      := ('mat' | 'bmat' | 'Bmat' | 'vmat' | 'Vmat' | 'matrix') '(' MatrixRow (';' MatrixRow)* ')'
MatrixRow   := Cell (',' Cell)*
Multline    := 'multline(' Cell ',' Cell (',' Cell)* ')'
```

In executable formulas, Cell is a nonempty expression. Separators apply only at
the current nesting depth. Multline must occupy the entire grouped display
after GroupedDisplayStart. It excludes top-level alignment marks, explicit
row breaks and individual row labels.

```text
Brace        := ('underbrace' | 'overbrace') '(' Cell (',' 'text' '=' Cell)? ')'
LongArrow    := ('xrightarrow' | 'xleftarrow') '(' Cell (',' Cell)? ')'
NamedOp      := ('op' | 'limits') '(' MathString ')'
SubequationStart := Indent '$$::' Identifier? Horizontal* Newline
```

MathString is a nonempty quoted string. Brace and arrow annotations are formulas.
After SubequationStart, use ordinary display row breaks and optional row labels.
Close with `$$`. Every row gets a suffix. A reference to the optional parent name
targets the first row.

```text
Gather := 'gather(' Cell (',' Cell)* ')'
GroupedRows := ('stack(' | 'gathered(') Cell (';' Cell)* ')'
Aligned     := 'aligned(' Pair (';' Pair)* ')'
Split       := 'split(' SplitRow (';' SplitRow)* ')'
SplitRow    := Pair | Cell
Pair        := Cell? '&' Cell
```

`split(x & =a; & =b)` occupies the entire display. Each row can have one
`&`. A row without it occupies the left column, as in `split(x+y; & =w)`.
The whole display shares one number, label or tag. With TeX spacing, even
a short preceding line gets the full display skip. LaTeX output uses the
`split` environment.

`aligned(x & =a; & =b)` can also appear inside an expression. Each row
requires one `&`. LaTeX output uses the `aligned` environment. Both forms
use top-level `;` to separate rows. Existing multiline displays with
`$$:name` and `\` row breaks retain their meaning.

`stack` and `gathered` set a single column within an expression, aligned left
or centred respectively. `gathered(a,b; c,d)` keeps the commas and produces two
rows. Rows cannot be empty or contain a top-level `&`. They carry no numbers.

Gather occupies an entire ordinary, grouped or subnumbered display.
Only top-level commas separate its rows. Top-level `&` and `\` are invalid.
`\tag("A")`, `\notag` and `\intertext("explanation")` are ordinary embeddings.
The paper template expects one row break on either side of the explanation.
