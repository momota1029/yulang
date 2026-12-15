# 型推論の到達範囲の実測と、進め方の転換

2026-12-15。対象は `yulang3` の HEAD `f05d8812a` に未 commit の作業ツリーを加えた状態。`cargo build --bin yulang` でビルドした `target/debug/yulang` を使った。
書き手は Claude（持ち主の依頼による）。§4 の方針は持ち主の言葉を引いたもの。§5 の規則は Claude が起草し、持ち主が 2026-12-15 に了承した。

## 1　何を測ったか

`yulang check --types FILE` を手元にある全部の例に通し、最初の診断を数えた。CLI は最初の診断で止まるので、ファイルごとに一つの原因しか見えない。

| 群 | 中身 | 件数 |
|---|---|---|
| `spec` | `spec/*.md` の ```` ```yulang ```` ブロック。自由な名前を含む断片が多い | 169 |
| `playground` | `web/playground/examples/*.yu` | 11 |
| `main__*` | yulang2（`main` 枝）で実際に動いていたプログラム。`examples/`、`tests/yulang/regressions/{runtime,effect,diagnostics}`、`tests/yulang/yulang-adversarial-corpus/` | 237 |
| `stripped__*` | `main__*`（diagnostics を除く）から `use` 行と `--`/`---` の行を消したもの。最初の壁の奥を見るため | 183 |

再現手順:

```sh
cargo build --bin yulang
python3 tools/census/check_types_census.py /tmp/census   # summary.md と results.json を書く
```

この版の結果の控えは [summary.md](../verification/2026-12-15-check-types-census/summary.md) にある。

## 2　結果

### 2.1　全体

| 群 | 件数 | 通った | `…` を含んで通った | 主な失敗 |
|---|---|---|---|---|
| main__examples | 34 | 16 | 1 | Unsupported 8、Unknown 4、Syntax 4 |
| main__…_runtime | 128 | 17 | 0 | Unsupported 70、Unknown 25、InconsistentTypes 9 |
| main__…_effect | 13 | 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| main__…_adversarial | 8 | 1 | 0 | Unsupported 4 |
| playground | 11 | 8 | 0 | 3 件はわざと型エラーにした例 |
| spec | 169 | 44 | 1 | Unknown 50（大半は断片の自由な名前）、Unsupported 36、Syntax 32 |

yulang2 で動いていた runtime の回帰 128 件のうち、yulang3 で型が付くのは 17 件（13%）。`use` 行と doc 行を消しても 24 件（19%）にとどまる。

### 2.2　入口で全体を落とすもの

一つの形が未対応なだけでファイル全体が落ちる。数は多いが、根は少ない。

| 原因 | 件数 | 例 |
|---|---|---|
| `Unsupported(UseDeclaration)` | 39＋spec 3（UseTree） | `use std::control::var::*` |
| `Unsupported(PathTail)`、`Unknown("std")`、`Unknown("file")`、`Unknown("path")` など | 約 40 | `std::time::clock`、`::console`、`file::…` |
| `Unsupported(Pattern)`（std の operation を handler の腕に書く） | 6（消した後 13） | `std::io::console::out::write text, k -> …` |
| `Unsupported(DocCommentDeclaration)` | 5 | 先頭の `-- Read a tiny .conf file…` |

doc コメントは `yu-syntax` がすでに読める（AGENTS.md）。型の段で捨てるだけで済むはずの形が、ファイルを丸ごと落としている。

### 2.3　宣言と式の未対応

| 原因 | 件数 | 例 |
|---|---|---|
| `TypeExpression` | 16 | effect 行つきの型 `[_] 'a`、`[log] unit`、`render_yumark 'format repr -> ['e] repr` |
| 1 引数の role とトップレベルの impl | 手で確認 | `role Sh 'a:` → `Unsupported(TypeExpression)`。2 引数の role を `struct … with:` の impl で書く形は通る |
| `OperatorChain` | 9（spec） | 文として置いた `hello`（関数を呼ばずに参照）、文として置いた `\x -> x + 1` |
| `TypeDeclaration` | 6 | `type box 'e 'a with: struct self: …`、`type handled` |
| `DerivesClause` | 2 | `struct … derives Eq` |
| `StructField`／tuple struct | 2 | `struct user_id(int)` |
| `EnumVariant` | 2 | `moved { x: int, y: int }`、`path from path_err` |
| `ActDeclaration` | 2 | `act pulse 'a:`、`act local = original with:` |
| `BindingHeader` | 2 | act の中の `my helper = 10` |
| その他 1 件ずつ | 10 | `"""` 文字列、`as list int`、`('b -> 'b)`、主語なしの `case:`、パターンの型注釈、`nullfix (if) =`、`struct … with: my p.secret` |

### 2.4　通るべきなのに型の失敗になるもの

わざとエラーにしたテスト（§2.6）を除くと、次が残る。

| 例 | 診断 |
|---|---|
| `sub: for i in 0: h i; return 1` に callback から `return` する（3 件） | InconsistentTypes |
| `my clean = line.trim; clean.trim`（`str_method_local_binding`） | InconsistentTypes |
| `my &x = with_val(1, do); &x = $x + 1`（`do_binding_state_protocol`） | InconsistentTypes |
| `([1, 2].each).list`（`nondet_each_method_list`） | InconsistentTypes |
| `net::listen 8080`、`net::serve 8080`（2 件） | InconsistentTypes |
| 単純な `{ my &x = 0; &x = $x + 1; $x }` | InconsistentTypes（手で確認） |
| 注釈のない handler 引数 `our h a = catch a: …` | InvalidHandler。`(a:[ask] _)` と書けば通る（手で確認） |

### 2.5　`…` になるもの

`…` は、型を表示できないときの CLI の代わりの表記（`crates/yu-core/src/bin/yulang.rs` の `unwrap_or("…")`）。手で確かめた範囲では、次の束縛そのものが `…` になる。

- `our h = \x -> x`（λ を値として束縛）
- `our xs = [1, 2]`（リストリテラル）
- `our p = point { x: 1, y: 2 }`（struct の値）

どれも、その値を使った先（`h 1`、`p.x`）には型が付く。推論はできていて、束縛した値の型を表示する経路が無い。

### 2.6　数えなくてよいもの

- わざとエラーにしたテスト: `subtype_fallthrough_*`、`not_callable_error`、`missing_record_field_error`、`not_record_error`、`pattern_mismatch_error`、`unhandled_*`、`04_computed_scc_cycle` など。diagnostics の群も同じ。
- spec の `Unknown(..)`: 大半は `f`、`x`、`cond` のような、断片の外で定義される前提の名前。
- `Syntax` 40 件: yulang2 と yulang3 の構文の差か、yu-syntax の穴かは未確認。

ただし `Unhandled(Mark { parent: 5, op: 0, weight: [] })` のように、診断に内部表現がそのまま出ている。これは期待どおりのエラーでも直す対象。

## 3　なぜこうなっているか

- 実装は「動く断片を一つずつ足す」形で育っている。`yu-core` は約 67,000 行・318 ファイルある。`effect/nominal/syntax/script/effects/tail/invoke.rs` のように、場合ごとに深く枝分かれしている。
- `compile_reporting` の先頭は、ソース文字列に `catch` と `junction` が含まれるか、`loop`／`last`／`next`／`redo` が含まれるかで経路を変えている（`crates/yu-core/src/effect/nominal/syntax/script.rs`）。これは言語全体を一様に扱う推論器の形ではない。
- Lean の側も同じ形をしている。`lean/Fresh/` は 939 ファイル・約 118,000 行ある。[Coverage.md](../../lean/Fresh/Coverage.md) 自身が「断片ごとに入力、型の意味、証明の前提が異なる」と書いている。
- 12/01 以降の commit は 533 件。大半が「Lean で〜を証明」「Rust で〜を通す」の対で、role の関連型・handler の行・条件付きリリースのような**深い**断片を磨いている。その間、`use`・doc コメント・1 引数の role・注釈のない handler・`&x` の更新といった**入口**は開いていない。
- AGENTS.md は「型推論の核の計算体系を Lean と文書で先に書き、実装はその核から導く」と定めている。断片ごとに前提の違う証明と実装を並べる今の形は、この順序から外れている。

## 4　持ち主の方針

持ち主の言葉（2026-12-15）:

> 未だに Unsupported とか `...` とか型で出てくるので、もうそこから潰しちゃえばいいのに
>
> 動く断片を足していく方法そのものにも異議を唱えたい感じがする（いきあたりばったりではなくてちゃんと動くものが欲しい）

## 5　規則（2026-12-15 持ち主了承）

1. **一本の道を全部の形に通す。** 新しい断片を深く磨く前に、構文木のすべての節点の種類が「名前解決 → 推論 → 表示」を通るようにする。最初は最小の扱いでよい。`Unsupported(K)` を返してよいのは、spec が「未定」とする形だけにする。
2. **ソース文字列の覗き見で経路を分けない。** `text.contains(..)` による分岐は撤去する。経路の選択が要るなら、構文木か推論の結果から決める。
3. **進捗はこの実測で測る。** 区切りごとに `tools/census/check_types_census.py` を回す。`main__*` と `stripped__*` の「通った」件数と、原因ごとの件数を報告に書く。件数を動かさない作業は後回しにする。わざとエラーにしたテストは、期待した診断で落ちることを確かめる。
4. **優先順。** 次の順で潰す。
   1. §2.2 の入口: `use`、doc コメントの読み飛ばし、std のパスとモジュール。
   2. §2.4 の通るべき型の失敗と、注釈のない handler。
   3. §2.3 の宣言・式・型式の未対応。
   4. §2.5 の `…` と、§2.6 の内部表現の漏れ。
5. **Lean は一つの核に対して書く。** 断片ごとに別の入力・意味・前提を持つ証明を増やさない。実装が扱う形を、一つの核の定義に対応させる。§1 から §4 の作業中は、新しい Lean の断片を足さない。
6. **意味を決めない。** spec に書いていない意味（std の各モジュールの中身、`use` の解決順など）に当たったら、選択肢と推奨を書いて止まる。テストの期待値を書き換えて通すことはしない。
