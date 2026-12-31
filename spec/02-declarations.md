# 章2 binding・可視性・module

状態の凡例は [README](README.md)。この章は binding、可視性（`my` / `our` / `pub`）、`mod`、`use` を扱う。
データ型（`struct` / `enum` / `type`）は章4、`act` は章5、`role` / `impl` / `cast` は章6 で書く。
配布単位とコード塊の単位（`realm` / `band`）は 2.6 に最小限で書く。

## 2.1 binding　〔カリー化は確定、他は仮採用〕

```yuami
my x = 1
our answer = 42
pub exported = answer
```

関数の引数は binding の頭部に直接書ける。これは**カリー化された lambda の糖衣**である（確定, 2026-11-04）。関数は実際にカリー化される。

```yuami
my add x y = x + y
// 同じ意味:
my add = \x -> \y -> x + y
```

- **再帰と再束縛**（確定, 2026-11-04）: 引数のある binding（関数）は自分自身を呼べる。引数のない値 binding は自分自身を指せず、右辺の同名は既存の束縛を指す。
  同じ scope で同名の `my` を再び書くのは許され、後のものが前のものを隠す。
  ただし `our` / `pub` の同名 binding を同じ module に 2 つ書くのはエラー（確定, 2026-11-04）。外から見える名前は 1 module に 1 つだけで、隠していけるのは `my` だけ。

```yuami
my fact n =
    if n == 0: 1
    else: n * fact (n - 1)     // 自己再帰

my a = 1
my a = a + 1                    // 右辺の a は 1 行目の a。結果は 2
```

- **参照の順序**（確定, 2026-11-04。D2・D3 を E15 で改訂）: 値制限を受けない binding（関数、lambda、literal、constructor）は、書く順番に関係なく互いを参照できる（相互再帰もできる）。
  関数適用を含む式（`b + 1` や `f 1`）のように値制限を受ける binding は、上から順に評価される。値制限を受ける binding 同士は、上下を入れ替えるとエラーになる。

```yuami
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

```yuami
my h x = x + late
my k = map h [1, 2]        // エラー: h は map に渡される。呼ばれたとみなし、h が参照する late は k より下
my late = compute 3

my k2 = \ys -> map h ys    // OK: lambda の中は、呼ばれるまで評価されない
```

- **規則の主語は、computed な束縛どうしの順序である**（確定, 2026-11-05）。computed な束縛 `k` の評価が、どんな経路でも computed な束縛 `late` を読みうるなら、`late` は `k` より先に評価されていなければならない。関数は、`k` が `late` を読むかどうかを調べる途中の手段である。
  - 名前で決まる呼び出し（`h 1`）や関数を渡すこと（`map h xs`）は、その本体が読む束縛を推移的にたどって数える。
  - 名前で決まらない呼び出し（`fs[0]` の結果を呼ぶ、引数として受けた関数を呼ぶ、など）は、安全側に倒す。モジュール内の関数の本体（lambda を含む）から参照される computed な束縛を、**すべて読みうる**とみなす。

```yuami
my h x = x + late            // 関数本体が computed な late を参照
my fs = [h]
my k = (fs[0]) 1             // 名前で決まらない呼び出し: late を読みうる
my late = compute 3          // k より後に評価される → エラー
```

- 値の cycle（`my a = make b` / `my b = make a`）は、この規則の特別な場合として拒否される（章4.7）。
- 関数の本体から、下にある値制限を受けない binding（literal など）を参照してもよい。
- 値制限を受ける binding を下に置いて、上の関数から参照することも許される（確定, 2026-11-04）。判定の原則は「**副作用の順番が変わったらエラー**」。
  関数が呼ばれるのが、参照先の値制限を受ける binding が評価されたあとなら通り、評価される前に呼ばれるならエラーになる。

```yuami
my f x = x + base         // 関数。本体は呼ばれたときに評価される
my base = compute 1       // 値制限を受ける（評価が要る）
f 2                       // OK: base の評価のあとで呼ぶ

my g y = y + late
g 2                       // エラー: late より前に g が呼ばれる
my late = compute 2
```

```yuami
my f x = x + base      // OK: base は literal
my base = 10
```


- block は文を順に評価し、最後の式を値として返す（式指向）。
- 素材にあった本体のない `pub declared` の形は、デバッグ用の名残りらしいので**仕様に採らない**（確定, 2026-11-04）。
- `our p.norm2 = ...` のように名前に dot を含む binding は **method の定義**になる。意味は章4・章6 で書く。
  書ける場所は `with:` の中に限らない。module のトップレベル、`role` や `act` の中にも書ける（確定, 2026-11-04）。
  何も要求しない method（`.tap` のように、どの型にも付けられるもの）もこの形で書く。本体に複数の文を書くときは、block の中で `;` を文の区切りとして使える。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。

```yuami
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

```yuami
struct point:
    x: int
    y: int
with:
    our p.norm2 = p.x * p.x + p.y * p.y    // companion へ出る
```

- **宣言の可視性を省くと `our` になる**（確定、2026-12-30 のユーザー決定）。
  `struct`、`enum`、`error`、`type`、`act`、`role`、`mod` と演算子の宣言に当てはまる。
  隠すときは `my`、`band` の外へ出すときは `pub` を書く。

```yuami
// shapes.yu
struct point { x: int, y: int }      // our struct と同じ
my struct cache { size: int }        // shapes の中だけ

// main.yu
mod shapes;
my p = shapes::point { x: 3, y: 4 }  // OK
my c = shapes::cache { size: 1, }    // エラー
```

  `use` で入れた名前の可視性は §2.4、`cast` は[章6.5](06-roles.md) に従う。
- `with:` の method や `act` の operation は、囲んでいる companion module へ出る。ここでは `our` を使う。
  公開した `act` でも、`our` の operation・method・関数は別の `band` から呼べず、handler の腕にも書けない。別の `band` に使わせるものには `pub` を付ける（確定、2026-12-31 のユーザー決定）。
  隠れた operation も、親の effect を覆ったかどうか（[章5](05-effects.md)）には数える。
- `struct` と `type` の `with:` の method と、`role` の member にも同じ規則を当てはめる。型や `role` を `pub` にしても、`our` の method と member は別の `band` から選べない（確定、2026-12-31 のユーザー決定）。
  見えるかどうかは、`act` の operation と同じく、名前を読む位置で決める。別の `band` にある関数の本体が `x.label` と書いていれば、呼び出す側の型の `label` も `pub` でなければ選べない〔仮採用、2026-12-31〕。
  `with:` の中に書いた `impl` は [章6.2](06-roles.md) に従う。
  隠れた method は無いものとして扱うので、同じ名前の field、method、`role` を自分の `band` で使える。
- 標準ライブラリの関数の本体が名前を読むときは、どの `band` の `our` の method も選べる〔仮採用、2026-12-31〕。
  `for` のように標準ライブラリの関数で動く構文が、利用者の型に `our` で書いた `fold` を使えるようにするためである。

```yuami
// realm の shapes.yu
pub struct point { x: int, y: int } with:
    pub p.norm2 = p.square p.x + p.square p.y    // 同じ band の中なので square を使える
    our p.square n = n * n

// 別の band の main.yu
use realm/shapes::point
my p = point { x: 3, y: 4 }
p.norm2          // 25
p.square 3       // エラー
```

- module の外へ出す top-level の helper は `pub` を使う。
- **標準ライブラリは、全体で一つの `band` として扱う**（確定、2026-12-31 のユーザー決定）。
  利用者のプログラムで使われうる名前には `pub` を付ける。`our` は、計算の途中の状態を受け渡す関数など、標準ライブラリの内部でしか意味を持たない名前に限る。
  標準ライブラリの `our` は、標準ライブラリの module どうしでだけ使え、利用者のプログラムからは見えない。
- 実装もこの対応に従い、`our` の名前は別の `band` から見えない（2026-12-31 に、宣言の種類ごとと標準ライブラリについてテストで確認）。

出典: ユーザー回答（Rust との対応）、`main:web/docs/ja/guide/pitfalls.md`「`our` と `pub` の違い」、`main:notes/design/yulang-language-report.md` §5.2
`pub(crate)` の「crate」に当たる単位は `band`（確定, 2026-11-04）。
素材にあった「`pub` は module 自身の型 pane にも公開する」という記述は、ユーザーも意味を把握していないため**仕様に採らない**（無視してよい, 確定）。

## 2.3 `mod` と test module　〔test module は言語仕様と確定、他は仮採用〕

```yuami
mod geometry:
    pub origin = (0, 0)

geometry::origin
```

```yuami
mod helper;        // 同階層の helper.yu（または helper/mod.yu）を子 module として読む
pub mod helper;    // どちらの形にも可視性を付けられる
```

```yuami
mod test named:
    my twice x = x * 2
    my answer = 42 assert_eq twice 21

mod test:
    my anonymous = assert true
```

- `mod test name:` は名前付き、`mod test:` は無名の test module を作る。通常の実行（`yuami run`）では飛ばされ、
  テスト実行（`yuami test`）では module 内の値の束縛を test として実行する。test module は言語仕様の一部（確定）。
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

```yuami
my secret = 1

mod inner:
    pub get = secret      // 親の my を参照できる
```

- 逆に、親から子の `my` は見えない（確定, 2026-11-04）。`inner::hidden` のように子の `my` を指すのはエラー。

出典: `main:web/docs/ja/reference/modules.md`

## 2.4 `use`　〔基本形と `local/` の版指定は確定〕

```yuami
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
  可視性を書かなければ、`mod math;` の規則（章2.2）により `math` は `our` になる。開いた名前は `use` の規則により、この module の中だけで見える。
- `local/` から読み込む場合、末尾に `v1.0.0` のように版を指定できる（§2.6）。ホスト名から始める経路は §2.7 に従う。
- `use` で入れた名前は、その module の中だけで効く。外から `a::map` のように辿ることはできない（確定, 2026-11-04）。
  外へ出すには可視性を付ける。`our use path::name` は同じ band の内側へ、`pub use path::name` は band の外へ出す。

```yuami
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

```yuami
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

```yuami
opt::just 1
out::write "hi"
```

同名の `mod` を自分で書いたら、companion module に**合流**する（確定, 2026-11-04）。`with:` で足したものと同じ場所に入り、後から外で足すこと（いわゆるモンキーパッチ）もできる。

```yuami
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

```yuami
use realm/helper::answer                      // current realm の別 band
use local/theme/colors::palette v1.0.0        // install 済みの realm
use band::inner::value                        // current band の root から
```

- 通常の module path は current band の中だけを探す。別 band は `realm/` や `local/`、§2.7 のホスト名を含む経路で明示する。
- `std::...` は標準ライブラリへの prebound alias。

出典: `main:web/docs/ja/reference/modules.md` §Realm と band の path、`main:spec/2026-06-26-local-realm-band.md`

**編集する realm と band〔確定、2026-12-26、設計者の回答と Y2 固定版〕**
実行を始めるファイルから上にたどって最初に `realm.toml` があるディレクトリを
プロジェクトのルートとする。見つからなければそのファイルの親ディレクトリとする。
`use realm/tools/helper::answer` は、このルートから見た `tools/helper.yu` の
公開名を参照する。別の realm を読み込んだ場合、その内部の `realm/` は
その版のルートを指す。`mod` は同じ band 内にとどまり、`band::` はその band の
ルートを指す。自分の band に戻る `realm/` は同じルートを参照する。

別の band から参照できるのは `pub` の経路と公開名である。別の band を介した循環と、
一つのファイルを別の band の子 module と band のルートの両方として使うことは
エラーとする。同じ版の同じ band を複数の経路で参照しても初期化は一度である。

**手元のライブラリの登録〔確定、同上〕**
`yuami realm install PATH [--version VERSION]` は、指定したディレクトリの
`realm.toml` にある `[realm]` の `name` と `version` を使って配布用のスナップショットを作る。
版は `--version` でも指定できる。両方の指定が異なる場合、または両方を省いた場合は
エラーとする。依存先はソースの `use` で指定し、`[dependencies]` は認めない。

```toml
[realm]
name = "theme"
version = "1.9.12"
```

登録先は `$YUAMI_LIB_DIR/realms/local/<名前>/<版>/` である。旧名の `YULANG_LIB_DIR` も使える。
指定がない場合はホームディレクトリの `.yuami/lib` を使う。既存の `.yulang` がある場合は
`.yulang/lib` を引き続き使う（2026-12-28 の改名に伴う CLI の移行。実装は
[manifest.rs](../crates/yu-core/src/effect/nominal/syntax/realm/manifest.rs)）。`local/` と `::` の間では、末尾に
band のパスを残す範囲で最長の登録名を選ぶ。出典は設計者の回答および Y2 固定版
`a58eefc31:spec/2026-06-26-local-realm-band.md`、同版の `crates/yulang/src/stdlib.rs`。
[名前解決と核の範囲](../notes/design/2026-12-26-local-realms.md)も参照。

**ローカルでの版の選択〔確定、2026-12-26、設計者の回答〕**　`local/` で参照する
realm について、`use` の末尾の指定に従ってインストール済みの版から候補を選ぶ。

| 末尾の指定 | 候補 |
| --- | --- |
| 省略 | すべての版 |
| `v1` | 先頭の数値が 1 の版 |
| `v1.9` | 先頭の二つの数値が 1 と 9 の版 |
| `v1.9.2` | 安定版 `1.9.2` だけ |
| `v1.11.0-preview.1` | プレリリース `1.11.0-preview.1` だけ |

候補がなければ解決に失敗する。以下は版が固定されていない依存先の選択規則である。
候補に安定版があれば、その中で最新版を選ぶ。
安定版が一つもなければ、候補のプレリリースの中で最新版を選ぶ。
版番号の数値部分は左から順に数値として比較する。

たとえば `theme` の `1.9.2`、`1.9.12`、`1.10.0`、`2.0.0` があるとき、
`use local/theme/colors::palette v1` は `1.10.0` を選ぶ。
末尾を `v1.9` に替えると `1.9.12`、`v1.9.2` に替えると `1.9.2` を選ぶ。

版指定の形と完全な版番号の照合は Y2 固定版 `a58eefc31` の
`spec/2026-06-26-local-realm-band.md` および `crates/yulang/src/source/realm_install.rs`
を参照した。部分指定の記法は同版の `notes/design/source-realm-band-plan.md` にある。
指定範囲、版番号の比較、安定版の優先は設計者の回答による。

**依存する版の固定〔確定、2026-12-26、設計者の回答〕**　プロジェクトのルートに
`yulang.lock` を一つ置き、`yuami run` で実行を始めるファイルごとに、直接・間接に
読み込むライブラリの解決済みの版とソースのハッシュを記録できる。
記録はプロジェクトのルートからの相対パスで区別する。
一つのファイルの記録を更新しても、ほかのファイルの記録は変わらない。

通常の `yuami run` は、実行を始めるファイルの記録を自動で適用する。
`yulang.lock` がない場合と、そのファイルに対応する記録がない場合には、
上の規則で版を選ぶ。`--lock` を付けない通常実行は、正常終了しても記録を新規作成しない。

**固定したソースの照合〔確定、2026-12-26、設計者の回答〕**　直接・間接の依存先を
固定するときは、解決した版とそのソースのハッシュを対にして記録する。
`yuami run` で記録を適用するときは、プログラムの実行前に、引き続き必要な
各依存先のソースのハッシュを記録と照合する。版番号が同じでもハッシュが異なる
場合はエラーとし、初期化も原稿の実行も行わず、`yulang.lock` を変更しない。

照合の単位は、依存先として解決した各版の `realm` 全体である。配布された
スナップショット内のソースは、原稿が読み込まない `band` のものも含める。
たとえば `theme` の `colors.yu` だけを読み込む原稿でも、同じ版に含まれる
`shapes.yu` の内容が変われば照合に失敗する。

照合の規則と範囲は設計者の回答による。Y2 固定版 `a58eefc31` の
`spec/2026-06-26-local-realm-band.md` と `crates/yulang/src/source/realm_install.rs` は
インストール時のスナップショットに版とソースのハッシュを持つ先例である。
同版の `crates/sources/src/realm.rs` の `collect_freezable_realm_files` と
`frozen_realm_snapshot` を参照。

**初めて固定する操作〔確定、2026-12-26、設計者の回答〕**　まだ記録のない
`paper.yu` を固定するには、次のどちらかを使う。

- `yuami lock paper.yu` は依存先の解決と型検査が成功したら、原稿を実行せずに
  解決した版を記録する。原稿の初期化や出力は行わない。
- `yuami run --lock paper.yu` は解決と型検査の後、原稿を一度実行する。
  プログラムが正常に終了した後に限り、その実行に使った版を記録する。

どちらも解決や型検査に失敗した場合は記録を作らない。`run --lock` で未捕捉の例外や
中断によって実行が終わった場合も記録を作らない。ほかの原稿の記録は保持する。

**固定した版の明示的な更新〔確定、2026-12-26、設計者の回答〕**　依存先と版指定が
変わっていない原稿に対して `yuami lock paper.yu` を繰り返しても、固定した版を維持する。
新しい版をインストールしただけでは、記録した版は変わらない。

`yuami lock --update paper.yu` は、対象の原稿が直接・間接に読み込むすべての
依存先について、各 `use` の指定範囲内で上の版選択規則を適用し直す。
完全な版番号で指定したライブラリ自体はその版を使う。その内部の `use` も
それぞれの版指定に従って更新の対象となる。
たとえば、原稿が `theme` を `v1.9.12` で指定し、`theme` が `ink` を `v2` で
指定しているとき、`theme` の版を保ったまま `ink` を `2.0.4` から `2.0.5` に更新できる。

同じ `realm` の同じ版番号には同じ内容を対応させる。内容を変更したライブラリは
新しい版番号で配布する。`--update` でも、選んだ版番号が記録と同じで
ソースのハッシュが異なる場合はエラーとする。これは直接・間接の依存先に共通である。
記録したハッシュを上書きせず、ほかの依存先の更新候補も保存しない。

通常の `lock` と同様に、原稿を実行せず、依存解決、ハッシュの照合、型検査が成功した後で
その原稿の記録を更新する。いずれかに失敗した場合は以前の記録を保つ。
ほかの原稿の記録は変えない。

版指定が変わっていない依存先について、`--update` で選ばれる版が固定した版より
古い場合、更新はエラーとし、その原稿の記録全体を保つ。たとえば `v1.9` で
`1.9.12` に固定していて、手元に `1.9.11` しかなければ更新できない。
古い版を使うには、ソースの版指定を `v1.9.11` のように明示的に変更する。
その場合は次の「固定済みの原稿の変更」に従う。

**固定済みの原稿の変更〔確定、2026-12-26、設計者の回答〕**　すでに記録のある
原稿で依存先を追加したとき、またはソースの版指定を変更したときは、追加・変更した
依存先について指定範囲から版を選ぶ。引き続き必要なほかの依存先は固定した版を使う。
たとえば `v1.9` で `1.9.12` に固定した原稿を `v2` に変更した場合、`v2` の
範囲で版を選び、その版で型検査と実行を行う。

依存関係の変更で、その原稿が直接にも間接にも参照しなくなった版は、原稿の
記録から削除する。直接の `use` を削除しても、同じ版がほかのライブラリ経由で
必要なら記録を保つ。削除するのはその原稿の記録に含まれる依存先の項目だけである。
ほかの原稿の記録とインストール済みのライブラリはそのまま残る。

最後の依存先を削除した場合も、原稿の相対パスに対応する記録は空のまま残す。
空の記録がある原稿は引き続き固定の対象である。後から依存先を追加した場合、
正常終了後にその版を記録する。原稿の記録自体がない場合にはこの自動更新は行わない。

`yuami run` は、プログラムが正常に終了した後に限り、依存先の追加、版の変更、
不要になった依存先の項目の削除をまとめて保存する。依存先の解決や型検査の失敗、
未捕捉の例外、中断による終了では変更前の記録を保つ。型検査だけを行う
`yuami check` でも記録は更新しない。

**実行後の保存失敗〔確定、2026-12-26、設計者の回答〕**　プログラムが正常に
終了した後で `yulang.lock` の更新に失敗した場合、CLI はプログラムの実行が
成功したこととロックの保存が失敗したことの両方を明示し、非ゼロの終了コードを返す。
保存前のロックを保ち、プログラムを自動で再実行しない。

**固定した版がない場合〔確定、2026-12-26、設計者の回答〕**　その原稿で引き続き必要な
直接・間接の依存先について、固定した版がインストールされていなければ、
プログラムの実行前にエラーとし、必要なライブラリ名と版を示す。
ソースの指定範囲に別の版があっても、その版で代替せず、ロックを変更しない。
利用者がソースの版指定を変更した依存先は、変更後の指定で解決する。

別々のファイルから同じ補助ファイルを読み込む場合も、実行を始めるファイルの
記録に従う。たとえば `paper.yu` と `trial.yu` がともに `shared.yu` を読み、
`shared.yu` に `use local/theme/colors::palette v1.9` があるとする。
`1.9.12` と `1.9.13` があり、`paper.yu` だけに `1.9.12` を固定すると、
`yuami run paper.yu` は `1.9.12` を、`yuami run trial.yu` は `1.9.13` を使う。

出典は設計者の回答。依存関係の記録については Y2 固定版 `a58eefc31` の
`notes/design/source-realm-band-plan.md` を参照した。

**複数の版の併用〔確定、2026-12-26、設計者の回答〕**　同じローカルの realm の
異なる版を同じスコープで使うときは、`as` で別々の名前を付けて読み込める。
別名は版指定の前に書く。次の例では `old_palette` が `1.9.0` の `palette`、
`new_palette` が `1.10.0` の `palette` を指す。

```yuami
use local/theme/colors::palette as old_palette v1.9.0
use local/theme/colors::palette as new_palette v1.10.0
```

出典は設計者の回答と Y2 固定版 `a58eefc31` の
`notes/design/source-realm-band-plan.md` にある別名と版指定の記法。

**版と名義型の同一性〔確定、2026-12-26、設計者の回答〕**　名義型を区別する際は、
その型を宣言した realm の解決済みの版を含める。異なる版で宣言された `struct` は、
宣言のパス、名前、フィールドがすべて一致しても別の型である。同じ宣言を
`as` で別の名前で読み込んでも型は変わらない。

たとえば `theme` の `1.9.0` と `1.10.0` のどちらにも `colors` で
`pub struct color { value:int }` を宣言したとする。変換規則がないとき、
`1.9.0` の `color` を `1.10.0` の `color` が必要な引数に渡すと型エラーになる。
名義型と無名 record の区別は [§4.3、§4.4](04-types.md) に従う。

### 名前

`realm` / `band` の名前は今のまま（確定, 2026-11-04）。

## 2.7 ホスト名で指定するライブラリ　〔確定、2026-12-26、設計者の回答〕

配布元をホスト名で指定する。ホスト名の直後の `/` から最後の `/` の手前までが
ライブラリのパスで、1 区切り以上を必要とする。ホスト名とそのパスの組が配布元の
ライブラリを指す。最後の `/` の後には外部へ公開する band の名前を一つ書く。
`::` の後は §2.4 の公開名、グループ、`*` の規則に従う。

```yuami
use github.com/team/theme/colors::palette as a v1.9
use packages.example.org/theme/tools/colors::palette as b v1.9
say a
say b
```

1 行目のライブラリは `github.com/team/theme`、2 行目は
`packages.example.org/theme/tools` である。両方とも band は `colors` となる。
境目は登録順や配布元の一覧によらない。ライブラリのルートにある `colors.yu` で
`pub use realm/tools/colors::palette` と再公開すれば、内部の
`tools/colors.yu` にある公開名もこの経路で提供できる。
`local/` と `realm/` には引き続き §2.6 の規則を適用する。

出典は 2026-12-26 の設計者の回答（ホスト名の直書き、最後の `/` で分割）。
先行案は Y2 固定版 `a58eefc31:notes/design/source-realm-band-plan.md`。
[設計と核の対応](../notes/design/2026-12-26-remote-realms.md)も参照。

**経路〔確定、同上〕**　ホスト名は ASCII の英数字とハイフンからなる DNS ラベルを
`.` で二つ以上つなぐ。ラベルの両端にハイフンは置かない。ポートはホスト名の直後に
`:8443` のように 1 から 65535 までの十進数で指定できる。ホスト名の大文字・小文字は
区別しない。HTTPS の標準ポートは 443 とする。ライブラリの各区切りには ASCII の
英数字と `-`、`_`、`.` を使える。空の区切り、`.` と `..` だけの区切りは認めない。
たとえば `use code.example.org:8443/my-lab/yu.stats/plots::draw v1` は
`my-lab/yu.stats` をライブラリのパスとする。パスの綴りを保ち、band と公開名には
従来の名前の規則を適用する。ホスト名を読み始めるのは `use` の経路の先頭に限る。

配布元とパスの組、解決した版、宣言元の band が型の識別に関わる。同じ
`realm.toml` を持つ二つの配布元の名義型も区別する。一つの配布元から異なる名前で
同じ版の同じ band を参照した場合には同じ宣言を使う。

**版と取得〔確定、同上〕**　版の指定、安定版の優先、原稿ごとの固定と更新は §2.6 に従う。
ネイティブ CLI は直接の依存先と、そこからの依存先に同じ規則を適用する。

| 操作 | 配布元への問い合わせ | `yulang.lock` への保存 |
| --- | --- | --- |
| `run FILE` | 固定した版が手元になければ復元する。固定がなければ、指定範囲の版が手元にないときに取得する。 | 追跡中または `--lock` 指定時の正常終了後。 |
| `lock FILE` | `run` と同じ。 | 検査の成功後。 |
| `fetch FILE` | 必要な固定版を復元し、指定範囲の新しい候補も取得する。 | 保存しない。 |
| `lock --update FILE` | 指定範囲の新しい候補を調べ、必要な版を取得する。 | 検査の成功後。§2.6 の降格禁止も適用する。 |
| `check`、`test`、言語サーバー、Playground | 問い合わせない。 | 保存しない。 |

`fetch` と `lock` はライブラリの初期化も原稿の実行も行わない。
`v1.9` を `1.9.12` に固定した原稿で、`fetch` が `1.9.13` を取得しても、次の
`run` は `1.9.12` を使う。`lock --update` に成功した後は `1.9.13` を使う。
ソースを変えたときの記録の扱いは §2.6 と同じである。

**配布と照合〔確定、同上〕**　`github.com` は公開 Git を使う。
ほかの配布元では、まずライブラリの直下にある `yulang.json` を HTTPS で取り寄せる。
この一覧の応答が HTTP 404 の場合に限って同じライブラリのパスを Git として調べる。
一覧の破損、候補の不在、各版のファイルの 404、通信失敗では方式を切り替えない。
ロックには配布元、版、取得方式、内容のハッシュを残し、Git ではコミットも記録する。
復元には記録済みの方式を使う。同じ版を別の内容に差し替えることはできない。

* 静的サイト用には `yuami realm pack PATH --out DIR` で、`DIR/yulang.json` と
  `DIR/1.9.12.json` のような版ごとのファイルを作る。いずれも UTF-8 の JSON とする。
  版ごとのファイルにソースとメタデータを収める。新しい版を一覧に加えることができ、
  既存の版の上書きは拒否する。
* Git では `v1.9.12` と `1.9.12` のどちらのタグも認める。タグから版を選ぶ際に、
  同じ版が異なるコミットを指す場合には解決を拒否する。
  ルートに `realm.toml` が必要で、`realm.version` は
  省略できる。記載した場合はタグの版と一致しなければならない。

**Git の固定版の復元〔確定、2026-12-26、設計者の回答〕**　固定した版が手元になく、
タグが別のコミットを指しているか削除されている場合も、記録した配布元に元の
コミットを要求する。取得したコミットと内容が記録に一致したときだけ復元する。
元のコミットを取得できなければ実行前に失敗し、別の版を選ばずロックも変更しない。
新しい候補を調べるときに同じ版が別のコミットを指していれば、差し替えを拒否する。

**通信の範囲〔確定、同上〕**　接続先は既定では公開アドレスの HTTPS とする。
LAN やループバックの利用は `YUAMI_PRIVATE_HOSTS` で利用者が指定したホスト名と
ポートの組に限る。資格情報と自動転送を使わない。`YUAMI_OFFLINE=1` を設定すると、
依存先の解決で通信しない。プログラムの実行中の入出力については §8 に従う。

2026-12-28 の改名後も旧名の `YULANG_PRIVATE_HOSTS`、`YULANG_OFFLINE` は
対応する新名が未設定のときに使える。
本節の取得、配布、保存、通信に関する出典は 2026-12-26 の設計者の回答。
[配布と更新の例](../examples/realm-band-cache/remote.md) を参照。
