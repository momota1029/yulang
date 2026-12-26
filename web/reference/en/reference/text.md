# Strings and text processing

Yulang uses `str` for strings.
Version 0.2.0-preview supports splitting and converting strings, matching patterns, searching with regular expressions, and reading and writing JSON.

## Interpolate values with `%{expr}`

String interpolation inserts the value of an expression at `%{expr}` in a double-quoted string.
Yulang uses the [`Display` role](./roles.md) to turn the value into text.
To format an integer in hexadecimal, put `x` or `X` immediately after `%`.

```yulang
my count = 15
say "Total %{count + 1} items"
say "Hex %x{count} %X{count}"
```

```text
Total 16 items
Hex f F
```

## Count characters and bytes with `len` and `to_bytes`

On a string, `len` counts **grapheme clusters**.
A letter and a combining accent count as one character.
After `std::text::str::to_bytes` converts the string to UTF-8, `len` counts bytes.

```yulang
my text = "e\u{301}猫"
my bytes = std::text::str::to_bytes text
say text.len
say bytes.len
say: std::text::str::index_range text: 1..<2
```

```text
2
6
猫
```

Here `e` and `\u{301}` form a single grapheme cluster.
`index_range` also counts grapheme clusters, starting at zero.
The range [`1..<2`](./collections.md) selects only the second character.
An out-of-bounds range aborts the program.

## Split and join strings with `split` and `join`

`s.split sep` splits `s` at each occurrence of the separator string `sep` and returns a `list str`.
`parts.join sep` builds one string by inserting `sep` between adjacent elements.

```yulang
my parts = "red, green, blue".split ","
my colors = parts.map: \s -> s.trim
say: colors.join "/"
say: "a=b=c".split_once "="
say: "abc".split_once "="
```

```text
red/green/blue
just ("a", "b=c")
nil
```

`trim` removes leading and trailing whitespace.
The example uses [`map`](./collections.md) to trim each part before joining them.
`split_once` splits at the first separator and returns the pair of strings in an [`opt`](./errors.md).
If the separator is absent, it returns `nil`.

Use `lines` to process a string one line at a time.
Each newline (LF) belongs to the preceding line.
A final newline leaves one more empty line.

```yulang
my raw = "left\nright\n"
say: raw.lines.fold []: \out line -> out + [line.len]
say: raw.lines.index(1).trim
```

```text
[5, 6, 0]
right
```

## Match a whole string with `~"..."` and `rule`

In a `case` expression, `~"GET :key"` matches `GET`, one space, and a word that it binds to `key`.
`:key` reads a sequence of letters, digits, or underscores.
If any input remains, `case` tries the next branch.
To capture the rest of a string, including spaces, end the pattern with `..`.

```yulang
my command s = case s:
    ~"GET :key" -> key
    rule { "SET " key = word "=" value = .. } -> key + ": " + value
    _ -> "unknown"

say: command "GET name"
say: command "GET name extra"
say: command "SET name=red fox"
```

```text
name
unknown
name: red fox
```

In a `rule`, the capture name and the pattern appear separately.
Here `key = word` corresponds to the shorthand `:key`.
Use [repetition and prefix parsing](./parsers.md) to control how much of the input to read.

## Find substrings with `std::text::regex`

`find pattern text` returns the first match from the left.
The outer [`result`](./errors.md) reports whether the pattern is valid.
The inner `opt` reports whether it matched.
`find_all` collects non-overlapping matches in the order they appear.

```yulang
use std::text::regex::*

say: find "[0-9]+" "a12b3"
say: find "[0-9]+" "abc"
say: find_all "[0-9]+" "a12b3"
case find "(" "abc":
    err _ -> say "invalid pattern"
    ok _ -> say "valid pattern"
```

```text
ok(just "12")
ok nil
ok ["12", "3"]
invalid pattern
```

A valid pattern with no match gives `ok nil`.
An invalid pattern gives `err` with a reason.
A regular expression can match part of a grapheme cluster.

Use `captures` to extract groups from the first match.
The first entry holds the entire match, followed by the parenthesized groups in numerical order.

```yulang
use std::text::regex::captures

say: captures "([a-z]+)([0-9]+)?" "abc"
say: captures "([a-z]+)([0-9]*)" "abc"
```

```text
ok [just "abc", just "abc", nil]
ok [just "abc", just "abc", just ""]
```

In the first pattern, the optional group needs at least one digit.
The input has none, so the group’s entry is `nil`.
In the second pattern, the group matches zero digits, so its entry is `just ""`.
If the whole pattern fails to match, `captures` returns `ok []`.

## Read and write JSON with `std::data::json`

`parse` reads the entire input as one JSON value and returns a `result value str`.
`stringify` writes a JSON value to a string and returns a `result str str`.
Both functions return `err` with a reason on failure.

```yulang
use std::data::json::*

my decoded = parse "[1.00, -0, true]"
case decoded.and_then stringify:
    ok text -> say text
    err why -> say why
```

```text
[1.00,-0,true]
```

Here [`and_then`](./errors.md) calls `stringify` only if parsing succeeds.
Numbers keep their original spelling, though whitespace around separators can change.
Objects keep name-value pairs in input order, including repeated names.

The specifications for [string patterns](https://github.com/momota1029/yulang/blob/main/spec/09-parser-dsl.md) and [JSON and regular expressions](https://github.com/momota1029/yulang/blob/main/spec/08-errors-std.md) are in Japanese.
