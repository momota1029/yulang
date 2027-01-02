# Updating the reference

[日本語](./README.ja.md)

Read the [English](./en/reference/index.md) and [Japanese](./ja/reference/index.md) editions as Markdown or build the site to search the chapters and standard library together.
The build runs `yuami doc` to collect source locations, documentation comments, and the types the compiler can display for `lib/std`.

## Preview locally

From the repository root, use Rust, Node.js, and npm to build the reference.
The reference shares the guide's VitePress installation, theme, and Yuami syntax highlighting.

```sh
npm ci --prefix web/docs
npm --prefix web run build:docs
python3 -m http.server 4173 --bind 127.0.0.1 --directory web/dist
```

Open [English](http://127.0.0.1:4173/reference/) or [Japanese](http://127.0.0.1:4173/ja/reference/).
The URL keeps the search term, for example `?q=split_once`.
For a full build including the Playground, see the [guide README (in Japanese)](../docs/README.md).

## Add a chapter and examples

1. Create a Markdown file with the same name in `ja/reference/` and `en/reference/`.
   Put the chapter title in the first `#` heading and use `##` for sections that readers can open from search results.
   Use inline code for symbols and function names in headings.
   Keep sections in the same order and match the example and output blocks and link destinations across editions.
   See the [translation guidelines (in Japanese)](../../notes/style/writing-rhythm-guide.md#翻訳対).
2. Add the chapter to both the [Japanese](./ja/reference/index.md) and [English](./en/reference/index.md) contents pages and to `chapters` in the [sidebar configuration](./.vitepress/config.mts).
   Use relative links such as `./functions.md` between chapters.
3. Put each standalone example in a `yuami` block followed by its standard output in a `text` block.
   Run the examples from the repository root to check the output.
   If `CARGO_TARGET_DIR` is set, point `--bin` at the executable in that directory.

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
python3 web/docs/tools/check_examples.py --bin target/debug/yuami web/reference/en/reference/*.md web/reference/ja/reference/*.md
```

Check shell commands, type listings, and examples that use multiple files separately.
The [post-build checks](./check.mjs) in `npm --prefix web run build:docs` verify chapter and section links, source lines, correspondence between editions, and sample searches.

Keep the `yuami doc` example in the [CLI chapter](./en/reference/cli.md) in one `yuami-fragment` block.
The build saves that program as `examples/main.yu` and uses the same compiler to generate `examples/api.html`.
If you change the example, review the type and emphasis assertions in the [build checks](./check.mjs).

## Document a library declaration

Add a [documentation comment](./en/reference/syntax.md) to a public declaration in `lib/std`.
For a one-line description, place `--` and the text on the preceding line at the same indentation as the declaration.
A blank line, another statement, or an ordinary comment breaks the association.
Search results display the text of the comment.

For an English translation, use the entire extracted comment as a key in [the translation table](./en/comments.json).
Update the key and translation together when editing the source comment.
The English edition falls back to the original text for new comments.
The build rejects obsolete keys so readers never see a translation of a comment that has changed.
The two editions share the same declaration headers and line numbers.

The [extractor](../../crates/yu-syntax/src/documentation.rs) walks the `yu-syntax` tree in [declaration order](./en/reference/library.md), sorting files by path.
A syntax error or an unrecognized public declaration stops the build.
Run the syntax tests and generate the JSON index with inferred types using the same command as the site build.

```sh
cargo test --locked -p yu-syntax --example reference_index
cargo run --locked -q -p yu-core --features syntax --bin yuami -- doc --std --json
```

On Pages, source links point to the revision identified by `GITHUB_SHA`.
Local builds link to `main` by default.
The [build script](./build.mjs) generates `lookup.json` and the section mapping in `alternate.json` for both editions.

## Update a project in the gallery

Each chapter in the [gallery](./en/reference/gallery.md) has a single `yuami-fragment` block with the full program.
[The build](./build.mjs) writes it to `examples/` under each edition's base URL, using the filename in [projects.mjs](./projects.mjs).
The same download appears on the tutorial and gallery pages.
Keep the other examples short and pair each `yuami` block with its output as usual.

When the program changes, run the downloaded file following the tutorial and refresh the corresponding files in [previews](./previews/).
The PDFs, the bell video, and their thumbnails use the edition's language. The game frames, chord audio, and silent video are shared.
For Solar Snap, the preview shows the drawing at 1.28 seconds with no keys pressed. For `gems.png`, click six gems and capture the 600 × 360 window.
The audio image shows the waveform of `chord.wav`, and the video posters show `scene.mp4` at 1.86 seconds and `echo-*.mp4` at frame 11 (counting from zero).
Check playback and downloads in both editions after building.
