# 章2 binding・可視性・module

状態の凡例は [README](README.md)。この章は binding、可視性（`my` / `our` / `pub`）、`mod`、`use` を扱う。
データ型（`struct` / `enum` / `type`）は章4、`act` は章5、`role` / `impl` / `cast` は章6 で書く。
配布単位とコード塊の単位（`realm` / `band`）は 2.6 に最小限で書く。

## 2.1 binding　〔カリー化は確定、他は仮採用〕

```yulang
my x = 1
our answer = 42
pub exported = answer
```

関数の引数は binding の頭部に直接書ける。これは**カリー化された lambda の糖衣**である（確定, 2026-11-04）。関数は実際にカリー化される。

```yulang
my add x y = x + y
// 同じ意味:
my add = \x -> \y -> x + y
```

- **再帰と再束縛**（確定, 2026-11-04）: 引数のある binding（関数）は自分自身を呼べる。引数のない値 binding は自分自身を指せず、右辺の同名は既存の束縛を指す。
  同じ scope で同名の `my` を再び書くのは許され、後のものが前のものを隠す。
  ただし `our` / `pub` の同名 binding を同じ module に 2 つ書くのはエラー（確定, 2026-11-04）。外から見える名前は 1 module に 1 つだけで、隠していけるのは `my` だけ。

```yulang
my fact n =
    if n == 0: 1
    else: n * fact (n - 1)     // 自己再帰

my a = 1
my a = a + 1                    // 右辺の a は 1 行目の a。結果は 2
```

- **参照の順序**（確定, 2026-11-04。D2・D3 を E15 で改訂）: 値制限を受けない binding（関数、lambda、literal、constructor）は、書く順番に関係なく互いを参照できる（相互再帰もできる）。
  関数適用を含む式（`b + 1` や `f 1`）のように値制限を受ける binding は、上から順に評価される。値制限を受ける binding 同士は、上下を入れ替えるとエラーになる。

```yulang
my even n = if n == 0: true else: odd (n - 1)     // odd は下にあるが参照できる
my odd n = if n == 0: false else: even (n - 1)

my a = b + 1     // OK: a は値制限を受けるが、b は literal なので下にあってもよい
my b = 2

my c = d + 1     // エラー: d も値制限を受けるので、c より上に置く
my d = f 1
my f x = x
```

- **判定は保守的に行う**（確定, 2026-11-05）。評価される位置（値制限を受ける binding の右辺や、module の文）に関数が現れたら、呼んでも、値として渡しても、その関数が呼ばれたとみなす。呼ばれたとみなした関数の本体が参照するものは、推移的に評価の依存として数える。
  実際には呼ばれないプログラムも拒否されることがある。`\y -> h y` のように lambda で包めば、評価される位置から外れる。

```yulang
my h x = x + late
my k = map h [1, 2]        // エラー: h は map に渡される。呼ばれたとみなし、h が参照する late は k より下
my late = compute 3

my k2 = \ys -> map h ys    // OK: lambda の中は、呼ばれるまで評価されない
```

- **規則の主語は、computed な束縛どうしの順序である**（確定, 2026-11-05）。computed な束縛 `k` の評価が、どんな経路でも computed な束縛 `late` を読みうるなら、`late` は `k` より先に評価されていなければならない。関数は、`k` が `late` を読むかどうかを調べる途中の手段である。
  - 名前で決まる呼び出し（`h 1`）や関数を渡すこと（`map h xs`）は、その本体が読む束縛を推移的にたどって数える。
  - 名前で決まらない呼び出し（`fs[0]` の結果を呼ぶ、引数として受けた関数を呼ぶ、など）は、安全側に倒す。モジュール内の関数の本体（lambda を含む）から参照される computed な束縛を、**すべて読みうる**とみなす。

```yulang
my h x = x + late            // 関数本体が computed な late を参照
my fs = [h]
my k = (fs[0]) 1             // 名前で決まらない呼び出し: late を読みうる
my late = compute 3          // k より後に評価される → エラー
```

- 値の cycle（`my a = make b` / `my b = make a`）は、この規則の特別な場合として拒否される（章4.7）。
- 関数の本体から、下にある値制限を受けない binding（literal など）を参照してもよい。
- 値制限を受ける binding を下に置いて、上の関数から参照することも許される（確定, 2026-11-04）。判定の原則は「**副作用の順番が変わったらエラー**」。
  関数が呼ばれるのが、参照先の値制限を受ける binding が評価されたあとなら通り、評価される前に呼ばれるならエラーになる。

```yulang
my f x = x + base         // 関数。本体は呼ばれたときに評価される
my base = compute 1       // 値制限を受ける（評価が要る）
f 2                       // OK: base の評価のあとで呼ぶ

my g y = y + late
g 2                       // エラー: late より前に g が呼ばれる
my late = compute 2
```

```yulang
my f x = x + base      // OK: base は literal
my base = 10
```


- block は文を順に評価し、最後の式を値として返す（式指向）。
- 素材にあった本体のない `pub declared` の形は、デバッグ用の名残りらしいので**仕様に採らない**（確定, 2026-11-04）。
- `our p.norm2 = ...` のように名前に dot を含む binding は **method の定義**になる。意味は章4・章6 で書く。
  書ける場所は `with:` の中に限らない。module のトップレベル、`role` や `act` の中にも書ける（確定, 2026-11-04）。
  何も要求しない method（`.tap` のように、どの型にも付けられるもの）もこの形で書く。本体に複数の文を書くときは、block の中で `;` を文の区切りとして使える。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。

```yulang
our x.tap f = { f x; x }        // どの型にも付く method
our p.norm2 = p.x * p.x + p.y * p.y    // トップレベルに書いても method になる
```

  他の module の型にも method を足せる（確定, 2026-11-04）。method は定義した module の名前空間に入り、
  `use` で見えるようにしたものだけが `p.norm2` で選ばれる。同名の method を 2 つ `use` したら曖昧エラー（impl が複数候補のときと同じ）。

出典: `main:docs/language/overview.ja.md` §block と binding、`main:notes/design/yulang-language-report.md` §5.1

### 実行と残りの型検査　〔確定〕

通常のスクリプトでは、実行に必要な型が決まった部分から実行してよい。
残りの型検査でエラーが見つかっても、既に行った出力などの副作用は残る。
実行がエラーで終わった場合も残りの型検査を行い、型エラーもあれば両方を報告する。

この許可は、使わない関数の型検査を省くことや、すべての型エラーに先立って
必ず出力があることを意味しない。[Yumark の出力形式の選択](yumark.md#実行時に出力を選ぶ確定)
には、両方の腕の描画を実行前に検査する規則がある。

出典　2026-12-18 のユーザー決定（実行後に残りの型推論を行うこと、
先行実行の副作用を許すこと、実行エラーと型エラーを両方報告すること）。
型検査の範囲は [§10.5.1](10-inference-core.md#1051-実行可能な制約生成) を参照。

## 2.2 可視性: `my` / `our` / `pub`　〔確定〕

Rust の `let` に対応づけると次のとおり（確定, 2026-11-04）。

| 語 | Rust での対応 | 見える範囲 |
| --- | --- | --- |
| `my` | `let` | その module の中だけ（private）。local binding は字句的な local |
| `our` | `pub(crate) let` | 同じ `band` の内側には見えて、外には出ない |
| `pub` | `pub let` | `band` の外へ出る |

```yulang
struct point:
    x: int
    y: int
with:
    our p.norm2 = p.x * p.x + p.y * p.y    // companion へ出る
```

- `with:` の method や `act` の operation は、囲んでいる companion module へ出る。ここでは `our` を使う。
- module の外へ出す top-level の helper は `pub` を使う。
- 現状の実装は、`our` と `pub` の差を**アクセス判定だけ**ではほとんど区別していない。上の対応が意図で、実装を合わせる側に倒す。

出典: ユーザー回答（Rust との対応）、`main:web/docs/ja/guide/pitfalls.md`「`our` と `pub` の違い」、`main:notes/design/yulang-language-report.md` §5.2
`pub(crate)` の「crate」に当たる単位は `band`（確定, 2026-11-04）。
素材にあった「`pub` は module 自身の型 pane にも公開する」という記述は、ユーザーも意味を把握していないため**仕様に採らない**（無視してよい, 確定）。

## 2.3 `mod` と test module　〔test module は言語仕様と確定、他は仮採用〕

```yulang
mod geometry:
    pub origin = (0, 0)

geometry::origin
```

```yulang
mod helper;        // 同階層の helper.yu（または helper/mod.yu）を子 module として読む
pub mod helper;    // どちらの形にも可視性を付けられる
```

```yulang
mod test named:
    my twice x = x * 2
    my answer = 42 assert_eq twice 21

mod test:
    my anonymous = assert true
```

- `mod test name:` は名前付き、`mod test:` は無名の test module を作る。通常の実行（`yulang run`）では飛ばされ、
  テスト実行（`yulang test`）では module 内の値の束縛を test として実行する。test module は言語仕様の一部（確定）。
- 引数を取る関数定義は補助関数として使い、件数に含めない。上の `named` では `answer` の 1 件だけを数える。
  区別は定義の左辺による。右辺がラムダである値の束縛も 1 件である。〔確定、2026-12-26〕出典はユーザーの設計判断。
- inline の `mod` は nested module を作る。ファイル形式の `mod name;` は `name.yu` または `name/mod.yu` を子 module として読み込む（確定、2026-11-04）。
- 探索先は入口として実行しても、親から読み込んでも同じである（確定、2026-12-16 のユーザー決定）。
  `math.yu` に `mod consts;` があれば、隣の `consts.yu` と `consts/mod.yu`、
  および `math/consts.yu` と `math/consts/mod.yu` を候補とする。
  `mod.yu` の場合はそのファイルがあるディレクトリだけを起点とする。
  候補のうち一つだけ存在する場合に読み込み、複数あれば曖昧としてエラーにする。
- module 内の path は `::` で辿る。
- 子 module は字句的に親の内側にあるので、親の `my` の名前も参照できる（確定, 2026-11-04）。

```yulang
my secret = 1

mod inner:
    pub get = secret      // 親の my を参照できる
```

- 逆に、親から子の `my` は見えない（確定, 2026-11-04）。`inner::hidden` のように子の `my` を指すのはエラー。

出典: `main:web/docs/ja/reference/modules.md`

## 2.4 `use`　〔基本形は確定、version は未定〕

```yulang
use std::data::list::map
use std::core::ops::{(+), (-)}
use my_module::old_name as new_name
use noisy::* without debug
```

| 形 | 意味 |
| --- | --- |
| `use path::name` | 名前を scope に入れる |
| `use path::name as alias` | 別名で入れる |
| `use path::*` | 見えているものを全部入れる |
| `use path::{a, b as c, (+)}` | group。記号の演算子は `(+)` と括弧で書く |
| `use path::{*, x, y as z}` | 全体を開き、`x` と別名 `z` を明示的に入れる |
| `use path::* without a, (+)` | glob から除く |

- 上の形（`use path::name`、`as`、`*`、group、`without`、演算子の `(+)` 表記）までを仕様として約束する（確定, 2026-11-04）。
- 中置演算子を選ぶとき、英単語は `within`、記号は `(~)` と書く。同じ group の中に `use mod ops::{within, matches, (~)}` と並べられる。〔確定、2026-12-26〕出典はユーザーの設計判断。
- `use mod math::*` は `mod math;` と `use math::*` を順に書く略記。パスの先頭を子 module として章2.3 の規則で読み、残りは通常の `use` と同じ規則で解決する。〔確定、2026-12-15〕 出典はユーザーの決定と `main:examples/realm-band-cache/README.md`。
- version 付きの import（`use provider/realm/band::path::name v1.0.0`）は realm / band の方針（2.6）とあわせて後で決める（未定）。
- `use` で入れた名前は、その module の中だけで効く。外から `a::map` のように辿ることはできない（確定, 2026-11-04）。
  外へ出すには可視性を付ける。`our use path::name` は同じ band の内側へ、`pub use path::name` は band の外へ出す。

```yulang
use std::data::list::map          // この module の中だけ
our use std::data::list::map      // 同じ band の中へ再公開
pub use std::data::list::map      // band の外へ再公開
```

- 再公開は同じ宣言に名前を付ける。値の初期化と型の一般化は元の宣言で一度だけ行う。
  `our x` を `pub use a::x as y` で再公開すると、`a::x` は元の可視範囲のまま、
  `y` は band の外にも出る。`my` の宣言は再公開を経ても定義した module の範囲を出ない。
  同じ公開名で同じ宣言を再公開したときは最も広い可視性を使う。
  公開型には元の宣言と再公開名をともに載せ、同じ名前と宣言の組は一度だけ載せる。
  〔確定、2026-12-16〕出典はユーザーの設計判断、および Y2 固定版
  `a58eefc31:crates/infer/src/module_table/query.rs` の `private_origin`、
  `tests/yulang/regressions/diagnostics/my_use_reexport_closure.yu`。

- 名前の衝突（確定, 2026-11-04）: glob（`use path::*`）で入れた名前と自分の定義がぶつかったら、自分の定義が勝つ。名前を指定した `use path::name` と自分の定義がぶつかったらエラー（`as` で別名にするか、片方を消す）。

```yulang
use std::data::list::*
my map f xs = ...                 // glob の map より、自分の map が勝つ

use std::data::list::map
my map f xs = ...                 // エラー: 名前指定の use と定義が衝突
```

- パスに続く group の中で `*` を一項として書ける。`use m::{*, x, y as z}` は
  `use m::*`、`use m::x`、`use m::y as z` と同じ名前を導入する。`*` は先頭、途中、末尾の
  どこにあってもよい。明示した導入名（ここでは `x` と `z`）は同じ scope の glob より優先する。
  別名を指定しても、元の `y` は glob の候補に残る。異なる宣言に同じ明示名を付けるとエラーになる。
  〔確定、2026-12-19〕出典はユーザーの設計判断。
  [構文と核の対応](../notes/design/2026-12-19-use-group-glob.md)を参照。

- 2 つの glob が同じ名前を持ち込んだ場合は、`use` した時点ではエラーにならず、その名前を実際に使ったときだけ曖昧エラーになる（確定, 2026-11-04）。使わなければ問題ない。

- 暗黙の prelude から glob で入った名前に対しても、同じ scope に宣言した関数を
  前方参照できる。`any 41` の後に `my any x=x+1` があれば結果は `42` である。
  〔確定、2026-12-16〕出典はユーザーの設計判断。
- 演算子の宣言は、`use` で import したファイルだけでその演算子が読める（章1.5）。
- 通常の entry file には `use std::prelude::*` が暗黙に付く。

出典: `main:web/docs/ja/reference/modules.md` §use、`main:notes/design/yulang-language-report.md` §3.1, §3.3

## 2.5 companion module　〔仮採用〕

`struct`、`type ... with:`、`enum`、`act`、`error`、`role` は、**同名の companion module** を作る。
body の中の `our` / `pub` はそこへ入る。`enum` / `error` の variant と `act` の operation も companion の member になる。

```yulang
opt::just 1
out::write "hi"
```

同名の `mod` を自分で書いたら、companion module に**合流**する（確定, 2026-11-04）。`with:` で足したものと同じ場所に入り、後から外で足すこと（いわゆるモンキーパッチ）もできる。

```yulang
struct point { x: int, y: int }

mod point:
    pub origin = point { x: 0, y: 0 }     // point::origin が companion に足される
```

合流した結果、同じ名前が 2 つできたら重複定義のエラー（確定, 2026-11-04）。

prelude が `just` / `nil` / `ok` / `err` のような標準 variant を re-export するので、通常は修飾なしで書ける。

出典: `main:web/docs/ja/reference/modules.md` §Companion module

## 2.6 配布単位とコード塊の単位　〔方針と名前は確定〕

**配布の単位**と**コードの塊の単位**は別であるべき、という設計（確定, 2026-11-04）。現状の素材では次の用語を使っている。

- `realm` — version を持つ解決空間。配布単位にあたる。
- `band` — realm の中の import / build の島。コード塊の単位にあたる。Rust の crate に近い役割だが、配布の単位ではない。可視性の `our` は band 単位で効く。

```yulang
use realm/helper::answer                      // current realm の別 band
use local/theme/colors::palette v1.0.0        // install 済みの realm
use band::inner::value                        // current band の root から
```

- 通常の module path は current band の中だけを探す。別 band は `realm/` や `local/` で明示する。
- `std::...` は標準ライブラリへの prebound alias。

出典: `main:web/docs/ja/reference/modules.md` §Realm と band の path、`main:spec/2026-06-26-local-realm-band.md`

### 名前

`realm` / `band` の名前は今のまま（確定, 2026-11-04）。
