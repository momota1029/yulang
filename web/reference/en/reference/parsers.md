# String patterns and parsers

Use `case` to check whether a pattern matches the entire input.
Use `read_prefix` to read a value from the start and pass the remaining text to another operation.

## Capture a word or the rest of a string with `~"..."`

`:name` captures a sequence of one or more letters, digits, or underscores.
At the end of a pattern, `{name = ..}` captures everything left, including spaces and punctuation.

```yulang
my route line = case line:
    ~"get :key" -> key
    ~"set :key {value = ..}" -> key + "=" + value
    _ -> "no match"

say: route "get title"
say: route "get title more"
say: route "set title red fox"
```

```text
title
no match
title=red fox
```

In the second call, the text after `title` prevents the first branch from matching.
To search for a substring, try a [regular expression](./text.md).

## Specify delimiters and captures with `rule`

`rule { ... }` matches its parts from left to right.
In the middle of a pattern, `..` captures the shortest string that lets the rest of the pattern match.

```yulang
my divide s = case s:
    rule { left = .. ":" right = .. } -> left + "/" + right
    _ -> "no delimiter"

say: divide "a:b:c"
say: divide ":b"
say: divide "abc"
```

```text
a/b:c
/b
no delimiter
```

The pattern can split at the first `:`, so `right` includes the second `:`.
The string before the delimiter can be empty.

## Control repetition with `*` and `*?`

`*` matches as many times as possible and never gives up a match if the next part fails.
`*?` starts at zero repetitions and adds one at a time until the rest of the pattern succeeds.

```yulang
my greedy s = case s:
    rule { "a"* "a" } -> true
    _ -> false

my shortest s = case s:
    rule { "a"*? "a" } -> true
    _ -> false

say: greedy "aaa"
say: shortest "aaa"
```

```text
false
true
```

In `greedy`, the repetition consumes all three characters, leaving nothing for the final `"a"`.
In `shortest`, two repetitions followed by the final `"a"` match the entire input.

| Pattern | Repetitions | Named capture |
| --- | --- | --- |
| `p*`, `p*?` | Zero or more | List |
| `p+`, `p+?` | One or more | Nonempty list |
| `p?` | Zero or one | `opt` |

## Read the start of the input with `read_prefix`

On success, `read_prefix input parser` returns a value with two fields wrapped in [`ok`](./errors.md).
`value` holds the result of the match, and `rest` holds the unconsumed text.

```yulang
use std::text::parse::*

my entry = rule { key = word "=" data = word }
case read_prefix "n=12;next" entry:
    ok found -> say: found.value.data + " / " + found.rest
    err _ -> say "parse failed"
```

```text
12 / ;next
```

If the pattern names any captures, `value` is a record containing only those fields.
With `rule { word "=" word }`, the two words form a pair in input order.

The [string pattern specification (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/09-parser-dsl.md) also covers alternatives and when the parser can backtrack.
