# 章9 parser DSL

状態の凡例は [README](README.md)。`~"..."` と `rule { ... }` は、**parser 値**を作る。`case` の arm に書くと、入力文字列を照合して capture を束縛する。
この章は DSL の見える意味だけを書く。背後の combinator（`token`、`word`、`rest`、`choice`、`many`、`some`、`optional`）と低水準の `parse` effect は `std::text::parse` の側の話。

## 9.1 `case` での照合　〔仮採用〕

```yulang
use std::text::parse::*

my request(source: str): str = case source:
    ~"GET :resource" -> resource
    _ -> "no match"
```


- **parser pattern は、pattern の一種であり、pattern を書ける場所ならどこにでも書ける**（確定, 2026-11-06）。`case` の arm の最上位だけでなく、record の field、tuple の成分、variant の payload などの中にも入れ子にできる。その位置の値（文字列）全体を照合し、capture を束縛する。

```yulang
case req:
    { method: "GET", path: ~"/users/:id" } -> user_page id    // record の field の中
```

  parser pattern は失敗しうる（refutable な）pattern なので、irrefutable な pattern だけを書ける場所（lambda の引数、`my` の分割代入。章3.4）には書けない。これは 3.4 の規則の帰結である。
- parser pattern は文字列だけを入力に取る。parse に成功し、**入力が残らず**、guard があれば真のときに、その arm が選ばれる。失敗すれば次の arm へ進む。
- `(request "GET users")` は `users`、`(request "GET users now")` は ` now` が残るので `no match`。

〔確定、2026-12-26 のユーザー決定〕`case` と `catch` の腕では、
短い名前を使った構成子の引数にも `~"..."` と `rule { ... }` を直接書ける。
`just ~"GET :item"`、`opt::just ~"GET :item"`、`just (~"GET :item")` は
同じ構成子が解決されたとき同じ値に合う。外側の構成子が合っても内側の照合が
失敗すれば、捕捉を渡さず後続の腕を試す。名前の解決、改行の境界、
失敗しないパターンを要求する場所は [§3b](03b-patterns.md) に従う。
核では [Fresh.Rule](../lean/Fresh/Rule.lean) の `payload_match` が、
外側のタグの一致と内側の全体一致をともに要求する部分を扱う。

〔確定、2026-12-26 のユーザー決定〕`word` の捕捉を反復したパターンにも、
`use` は要らない。たとえば `xs = word*` は `list str`、`x = word?` は `opt str` を束縛する。
照合に使ったハンドラから、`word`、`read_prefix`、`parse::item` などの名前は
利用者のスコープに入らない。利用者が関数や操作を直接呼ぶ場合は従来どおり
`use std::text::parse::*` を使う。

## 9.2 短い形 `~"..."`　〔記法を仕様に載せると確定〕

| 形式 | 意味 |
| --- | --- |
| `text` | `text` に完全一致する。何も束縛しない |
| `:name` | `word` を実行し、その `str` を `name` に束縛する |
| `{parser}` | `parser` を実行し、値は捨てる |
| `{name = parser}` | `parser` を実行し、戻り値を `name` に束縛する |
| `{name = ..}` | 後続の項目の直前までを `str` で `name` に束縛する |

- `:name` は英数字か `_` を 1 文字以上消費し、それ以外の文字の直前で止まる。隣り合う `:name` の間にはリテラルの区切りが要る。
- 〔確定、2026-12-26 のユーザー決定〕分岐の最後の `..` は空白や句読点を含む残りをすべて返す。
  途中の `..` は後続が通る最短の文字列を返す。空文字列から書記素ごとに試し、
  全体一致と前方一致は §9.3 の最短一致と同じ条件で区別する。長い形にも適用する。
  たとえば `rule { left = .. ":" right = .. }` で `"a:b:c"` を照合すると左は `"a"`、右は `"b:c"` になる。
  核の `Fresh.Rule.first_span` は、順に渡された候補のうち最初に成功した位置の
  手前を捕捉することを扱う。Unicode の境界判定は仮定する。

```yulang
~":method /:resource/{tail = ..}"
// "GET /users/42/edit" → method=GET, resource=users, tail=42/edit
```

## 9.3 長い形 `rule { ... }`　〔仮採用〕

```yulang
case source:
    rule { left = word ":" right = word } -> left + "/" + right
    _ -> "no match"
```

- 同じ分岐の項目は 1 つの sequence になる。文字列リテラルは完全一致する token、`word` のような識別子は parser 値の参照。
- `name = parser` で 1 つの項目の戻り値を束縛する。複数の capture は 1 つの record になり、その field が arm の中の束縛になる。

| 反復 | 回数 | capture する値 |
| --- | --- | --- |
| `parser*` | 0 回以上 | `list` |
| `parser+` | 1 回以上 | 空でない `list` |
| `parser?` | 0 回か 1 回 | `opt`（0 回は `nil`） |

- **通常の反復は greedy**（仕様として約束する, 確定, 2026-11-04）。後続の項目が失敗しても、完了したマッチをやり直さない。`rule { "a"* "a" }` は `"aaa"` にマッチしない。
- **選択 `left | right`**（backtrack も仕様として約束する）は左から順に試す。左が途中まで入力を消費して失敗しても、分岐前の位置に戻って右を試す（backtrack）。
  1 つの分岐が成功したら、後ろの分岐は試さない。入力全体の検査は選択の後なので、`rule { "a" | "ab" }` は `"ab"` にマッチしない。

〔確定、2026-12-26 のユーザー決定〕最短一致の `*?` は 0 回、`+?` は 1 回から始め、
その位置で後続を試す。前方一致なら後続が通る最初の回数で止まり、
全体一致なら入力の最後まで通る最初の回数で止まる。例えば `"aaa"` に
`rule { "a"*? "a" }` を適用すると、全体一致では 2 回反復し、
`read_prefix` では反復せずに `"aa"` が残る。入力の進まない成功を繰り返さない。
捕捉の型は同じ下限の通常の反復と同じである。

後続の再試行では `parse` の入力と行・列を試行前に戻す。失敗した試行の捕捉は
捨てる。出力など、それ以外の効果は試すたびに発生し、取り消さない。
[Fresh.Rule](../lean/Fresh/Rule.lean) の `positions_stall` は同じ入力を繰り返さない
こと、`first_success` は候補列で最初に成功するまでの試行の観測順を扱う。
候補列の生成と任意の効果ハンドラの対応全体は対象に含めない。

## 9.4 parser 値と prefix 実行　〔仮採用〕

どちらの形も、関数に渡せる parser 値を作る。`case` の parser pattern と違って、`read_prefix` は**入力が残ってもよい**。

〔確定、2026-12-26 のユーザー決定〕`read_prefix` は成功した照合の値を
`value` に、消費しなかった入力を `rest` に入れる。パーサ値を別の関数に
渡したときも、同じ照合と同じ戻り値の型を使う。

- 名前を付けた項目があれば、その項目だけをフィールドとするレコードを返す。
- 名前が一つもない長い形では、値を返す項目が 0 個なら `()`、1 個ならその値、
  複数なら書いた順の組を返す。`rule { word ":" word }` の値は `(str, str)`。
  区切りの文字列や名前なしの `..` は数に含めない（Y2 `a58eefc31` の
  `crates/infer/src/lowering/rule_lit.rs`、`lower_rule_item`）。
- 短い形では名前のない結果を捨てる。補間に複数の項目があっても順に実行する。

核の `Fresh.Rule.prefix_whole` は通常の分岐で全体一致に必要な残りの条件を、
`collect_map` は型と値に同じ並びで項目を選ぶ部分を扱う。

```yulang
my assignment = rule { key = word "=" value = word }

case read_prefix "name=alice;rest" assignment:
    result::ok found -> (found.value.key + "/" + found.value.value + "/" + found.rest).say
    result::err _ -> "no match".say
```

### 9.4a 文字列用の parse の型引数　〔確定、2026-12-16〕

出典は Y2 `a58eefc31:lib/std/text/parse.yu` の宣言と、4 引数の復元、省略、文字の区別に関する設計者の回答。

`act parse 'item 'err 'pos 'snap` の 4 引数は、順に読み取る要素、失敗の値、位置、保存した状態を表す。
文字列用の `run_prefix_str` は `[parse char str_error (int, int) (str, int, int)]` を扱う。
この型引数を推論できるときは `[parse]` と書ける。

- `item()` は書記素を 1 個読み進めて `char` を返す。末尾では失敗する。文字列への変換は `.to_string` で行う。
- `fail e` は `'err` を渡し、継続を再開しない。`eof()` は末尾かどうかを返す。
- `pos()` は行と列を返す。`snapshot()` が返す残りの入力・行・列を `restore` に渡すと、その位置から読み直せる。
- `advance n` は入力末尾までの範囲で進む。文字列用の prefix 実行では `cut()` は位置を変えずに再開する。

## 9.5 実装上の制限の扱い

〔確定、2026-12-26 のユーザー決定〕従来、本節に実装上の制限として挙げた
途中の `..`、最短一致、複数項目が返す値、短い形での複数項目は §9.2–4 に従う。
実装で受理できない場合も、言語の制限とはしない。

## 確認してほしい点

なし（L1〜L3 は反映済み）。
