# 継続の再開と callback の捕捉許可

2026-12-17。調査の基準は origin/main の `127eac4bd`。
依頼のローカル資料は `notes/handoff/2026-12-17-hygiene-repair.md` と
`notes/verification/2026-12-17-hygiene-probe/`。以下の番号は同ディレクトリのファイル名の先頭に対応する。
実装パスは特記しない限り `crates/yu-core/src/effect/nominal/syntax/script/` を起点とする。

初回は A と C を修正し、B と D は原因の調査までを記録した。追加の判断を受けた B と D の修正と再検査は末尾に記す。

## A　再開時に増える境界

**原因**　要求の保護を送信時に同じ親を扱う handler の一覧に絞り、裸の継続を再開した時点で新たに間に入った handler へ捕捉時の制限を引き継いでいなかった。

`1` の命令を一時的に追跡すると、外側から境界 0, 1 の順で、最初の `get` は PC 2 で非表示先なし、
callback の `get` は PC 3 で非表示先が 1 だった。PC 10 で 1 の継続を再開したときの境界は 0, 8。
後者の要求に 1 しか記録されず、8 が 1000 を返していた。
`1b` では `ret` に対して境界 2 の許可がないのに、2 は `ask` を扱うため記録から落ちた。
このため別の親を扱う handler を挟んでも同じ破れが起きた。

- `effects.rs` と `effects/shared.rs` は要求ごとに、別の親を扱う境界も含めて許可のない境界を記録する。
- `effects/reply.rs` の `Shot::route` は、捕捉した境界で保護されていた出現について、再開側で増えた境界も隠す。境界の ID は開始命令の位置で、元の外側は捕捉元より前にある。再開位置自体の許可も適用する。後から応答経路が増えた場合も同じ関数で計算する。
- `crates/yu-core/src/recursive/branch/vm/handlers.rs` は裸の再開を横切る実際の要求について同じ判定をする。再開命令は間の境界を保持する。同じ operation の局所の要求まで一律に隠すと `1501` の例が壊れる。元の handler を再設置する呼び出しにはこの追加分がない。

再帰の途中で追加される callback の型を照合する `effects/late.rs` では、同じ親を扱える境界に限って送受信先を比較する。`script_bind` で `log` と無関係な `search` の境界まで一致させると、後から加わった呼び出しが `Unsupported(CallTail)` になった。再開に使う各出現の記録は残し、同じ送受信先の間でだけ型の制約をまとめた。

[回帰テスト](../../crates/yu-core/tests/script_resumed_hygiene.rs) には腕の外で別の関数から再開する例（501）、三重の包み（501）、同じ継続を 1 と 2 で再開する例（501 + 502）、同じ継続内に局所の `get` もある例（1 + 500 + 1000）、明示許可 `[_]`（100001）を含めた。

## C　外へ返した継続の順序

A だけを直しても `4` は `Unhandled`。`grab` が PC 2 の要求を必ず捕捉して継続を返すと、
PC 3 の callback へ進めるのは再開後だけである。外側の検査では元の PC 3 と再開の PC 17 の両方が
同じ要求の発生位置になり、PC 3 の後続に PC 17 が残った。再帰する `4b` はこの余分な要求も扱えるため差が隠れた。

`effects/graph.rs` と `effects/emit.rs` では、通常の到達可能性と全域の捕捉で止めた到達可能性を比較する。
捕捉の先にしかない元の位置を、外側の継続の開始点から外す。元の要求は静的な残余行に残し、実際に再開する位置は回数分残す。
各探索はグラフの頂点と辺を一巡し、経路の組合せは列挙しない。条件分岐で迂回できる位置、部分的な捕捉、要約された呼び出しを必ず止まる位置とは扱わない。再設置があるときも保守的なままとする。

[回帰テスト](../../crates/yu-core/tests/script_suffix.rs) で `4` と `4b` に加え、二度の再開、再開後の別の要求、捕捉を迂回して二回要求する分岐、継続を捨てても外側の許可がない場合の拒否を検査した。

## 核と未証明の範囲

[FieldInference](../../lean/Yulang/FieldInference.lean) は腕に継続を関数として束縛する。
[PartialEvaluation.run](../../lean/Yulang/PartialEvaluation.lean) の `.boundary` は計算に `mapRequests` を適用する。
[Directed.Computation](../../lean/Yulang/Directed.lean) の変換は再開後の計算にも再帰し、shallow な捕捉では元の handler を自動で再設置しない。
したがって、新しい handler の下で再開しても、核で既に入っている保護は継続に残る。
`default_zero_boundary_noncapture` は対象座標が元々 0 という仮定を持つ。−1 が +1 で 0 になる場合には適用できない。
[RecursiveForwarding](../../lean/Yulang/RecursiveForwarding.lean) の `forwarded` と `first_capture` は与えた経路上の転送・捕捉を扱う。

[RecursiveExecution.sound](../../lean/Yulang/RecursiveExecution.lean) の結論は解決済みの核での
`ValidDecls`、推論成功、`Instance`、`EnvRel` の下での `SafePrefix` と `LinkedDecls`。
ソースからの境界の挿入、符号付き重みと VM の非表示先の対応、C の到達可能性の実装、個々の数値結果や誤拒否の不在までは証明しない。今回は Lean の変更・再監査を行っていない。

## B　多相な引数を通ったときの許可（初回調査時点）

`3` の本質は次の経路にある。`esc::run` は `ret` の payload を返す。

```yulang
our expose (h: _ -> [_] _) = esc::run:
    h 0
    "inner"
our apply f x = f x
our cb = \i -> esc::ret (i + 7)
our bad() = esc::run:
    apply expose cb
    "outer"
```

- 公開スキーム側。`rows/source.rs` で拾った許可は `rows/graph/project.rs` の `Atom::Import` を経て `rows.rs` の `Instance::open_row` が `g.opened` に登録する。`apply` の `'a` を開く `Ty::Input` / `Ty::Output` では、後から関数が入るときの保護を記録しない。`rows/graph.rs` で実引数と仮引数の矢印をつなぐと `expose` の `[_]` がそのまま効く。`rows/graph/routes.rs` が捕捉した操作を `removed` に載せ、`Atom::Return` の具体化が残余を取るため、内側が `ret` を受けて外側の正常終了は `str` という判定になる。
- 実行用の境界。`effects/callback.rs` の `parameter` は `Plain` の引数に `hidden_callback` を使う。`protect_fields` は組や record の中にも及ぶ。`Callback::cross` の `meet` で `Hidden` の後の `Glob` は `Hidden` のまま。呼び出すときに元の環境とこの制限を使うため、`ret 7` は外側まで抜ける。
- 差の境目は `cb` 自体が先に保護されたかどうか。`3b` は公開型が全て `() -> str`。束縛 u1、関数の戻り u2、`(\f -> f cb) expose` の u7 は `outer`。`our id x = x` を定義した `(id expose) cb` も同じで、先に運ばれるのは `expose` だけであり、戻るときは `apply.rs` の `release_since` が境界を閉じる。組 u3、record u4、パイプ u5、部分適用 u6、ラムダ経由 u8、二重の適用 u9 は `7`。`(\h -> expose h) cb` も `7` なので、直接ラムダを呼ぶこと自体は基準にならない。

`apply.rs` の `finish` は無注釈の関数を実際の戻り値からコンパイルする。`lists.rs` が要素のスロットをまとめ、`Expr::Select` を `crates/yu-core/src/recursive/branch/compile.rs` が合流させる。
後段では整数と文字列の両方を持てるため `3c` は `[7, a]` を出す。`our vals() = [bad(), "a"]` で取り出すと公開型も `() -> list str` となる。固定した `my a: list str = [bad(), "a"]` は `Branch(Inconsistent)` になる。固定済みのリストの共変変換を経た結果ではない。

`my a: str = bad()`、`say (bad() + "!")`、`say (bad().len)` も `Branch(Inconsistent)`。
`crates/yu-core/src/recursive/branch.rs` の `Program::closed` は補助関数の失敗を元の関数へ対応付ける。
`../script.rs` のトップレベルは合成した関数 0 で、`sites[0]` がファイルの根のため全体を指す。
一方、今回の `say (bad() + 1)` は先の検査の `InconsistentTypes` で式の範囲を指した。

| 判断 | `bad()` と `vals()` | 外の `esc::run` を除いた `through() = apply expose cb` |
| --- | --- | --- |
| 実行に合わせる | `7` と `[7, a]`。公開型に `int` も含める | `esc` を行に残し、外に handler が必要 |
| 型に合わせる | `outer` と `[outer, a]`。`str` を保つ | 内側で捕捉して `7` が返る |

現状の `through` は未使用だと `() -> int | str` で `esc` が消え、呼ぶと `Unhandled`。
`our apply f (x: _ -> [_] _) = f x` と明示する対照では `bad()` が `outer`、`vals()` が `[outer, a]`、`through()` が `7` になった。
第5.4節の既存の保護を維持するなら前者を推奨する。初回の変更では両案とも実装を保留した。

## D　標準の sub と自作の sub2（原因調査のみ）

`lib/std/prelude.yu` の `prefix(return) 1.0.0 = sub::return` から `../prelude.rs` の `Escapes::resolve` が、
再開不能な操作と payload をそのまま返す handler を検出する。`expression.rs` から `flow.rs` の
`sub`、`handle`、`close` へ進み、正常終了の値を保存する。標準名そのものが判定条件ではない。

`sub2` は `effects/methods.rs` の `Data::Handler` から通常の `effects/emit.rs` へ進む。
要求のない本体にも `ret a, _ -> a` の腕を生成し、`Ty::Param` から `Port::Pending` が残る。
正常終了の組の `Product` とこの未確定のポートを `join_arms` に渡すと `effects/escape.rs` の
`join_closures` が拒否する。到達不能な腕を省く既存条件は `Product` と `Scalar` の組だけを扱う。
`just 1` と関数でも同様の失敗があり、整数とリストは通る。実際に組を payload として投げる場合は別途、送信側の対応も必要になる。


## 実行記録

基準版と修正版で同じ入力を渡した。`P` は上記の probe ディレクトリへの絶対パスで、実行ファイルは各ビルドのものを使った。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
Y="$CARGO_TARGET_DIR/release/yulang"
for f in "$P"/*.yu examples/effect-hygiene/*.yu; do "$Y" run "$f"; done
for f in examples/effect-hygiene/*.yu; do "$Y" run --print-roots "$f"; done
"$Y" check --types "$P"/3b*.yu
```

| 入力 | 基準版 | 修正版 |
| --- | --- | --- |
| 1 | 100001 | 501 |
| 1b | 1077 | 77 |
| 1c | 100001 | 501 |
| 1d | 501 | 501 |
| 1e | zz! | none |
| 1f | Branch(Inconsistent) | none |
| 2 | 1, 1000, 2, 1000, 3, 1000, end | 1, end |
| 3 | 7 | 7 |
| 3b | outer, outer, 7, 7, 7, 7, outer, 7, 7 | 同左 |
| 3c | [7, a] | [7, a] |
| 4 | Unhandled | 501 |
| 4b | 501 | 501 |
| 5 | InconsistentTypes (231..243) | 同左 |
| 5b | (1, 2) | 同左 |

`2` と `3b` のコンマは改行を表す。`examples/effect-hygiene` の 01 は `22` と `run roots [()]`、
02 は `run roots [(0, "done", <closure>)]`、03 は `run roots [1]` で前後一致。3 本とも終了コード 0。

```sh
cargo test --locked -p yu-core --all-features --test script_resumed_hygiene
cargo test --locked -p yu-core --all-features --test script_suffix escaped_suffix
cargo test --locked -p yu-core --all-features --test script_suffix path_around
cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --test script_bind the_outer_handler
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
CARGO_BUILD_JOBS=5 cargo test --config profile.test.package.yu-syntax.opt-level=1 --no-fail-fast --locked -p yu-core --all-features --lib --tests -- --test-threads=4
```

個別テストは 4 件、1 件、1 件、1 件が成功。整形、依存グラフ、workspace の検査は成功。
yu-core のライブラリと統合テストは成功 1,738、失敗 0、無視 12。
[既知の debug での深さ制限](2026-12-17-yumark-blocks.md) に合わせ、全体テストでは yu-syntax だけ opt-level=1 とした。
通常の debug 設定では上の新規テストを個別に実行し、全体は再検査していない。

release 版で `w(x: [_] _) = catch x: ask::get(), k -> k 1000` を 1, 2, 3, 5, 8 段重ねて `1` の内側の捕捉を置き換えた。
各深さで裸の再開を `k 1`、`k 1 + k 2`、`k 1 + k 2 + k 3` とすると 501、1003、1506。
`h` に `_ -> [_] _` を明記した `k 1` では 100001。計 20 件一致。
今回の検証はネイティブ版で行った。Playground の Wasm 実行、一般の再帰経路の網羅、性能計測は対象外。

## 追記　B と D の修正（2026-12-17）

`10707ab2f` で再現した後、持ち主の判断に従って B は実行時の保護に合わせ、D は通常の handler で扱えるようにした。

### B　多相な仮引数の保護（`9c9bb9ba3`）

型変数を具体化してから見つかる callback に対して、行の伝播が最初の仮引数の境界を落としていた。
[第5.4節](../../spec/05-effects.md) に従い、`Scheme::instantiate` で具体化前の矢印を、
ラムダでは各仮引数の矢印を記録する。`rows/graph/routes.rs` の `parameter_boundary` は
値の形が決まってから、仮引数に入った関数の潜在行から、その呼び出しや返り値の行までをたどる。
関数に後から渡す引数は含めない。境界の内側に捕捉や payload の受け取りがあるときだけ、
既存の `traverse` で許可のない要求を出口へ直接通す。これで行からの除去と payload の受け渡しが同じ経路になる。
最初の出口で探索を止める。`id` のように入口がそのまま出口になるときに経路を自分自身へ短絡すると、
弱い型変数を共有する handler の残余行が失われる。

[回帰テスト](../../crates/yu-core/tests/script_rows/families.rs) と release 版の結果は次のとおり。

| 入力 | 修正後の公開型 | 実行または診断 |
| --- | --- | --- |
| 3 の `bad` | `() -> int \| str` | `7` |
| 3b の u1, u2, u7 | `() -> str` | `outer` |
| 3b の u3–u6, u8, u9 | `() -> int \| str` | `7` |
| 3c を `our vals() = [bad(), "a"]` として取り出す | `() -> list (int \| str)` | `[7, a]` |
| 外の捕捉を外した `through` | `() -> [esc int] str` | handler なしの呼び出しは `Unhandled` |
| `(id expose) cb`、`expose (id cb)`、`apply` の `x` に `_ -> [_] _` を明記 | `bad: () -> str` | `outer` |

`our fixed(): str = bad()` も拒否する。初回に調べた診断の範囲を一般に狭める変更は含まない。

### D　中断する操作に渡す値（`4af9fb3d9`）

`effects/emit.rs` は捕捉可能な送信が一つもない場合、未確定の scalar/list 用スロットと
正常終了で得た組などを無理に合流させない。後から分かる再帰の送信も含めて到達を判定する。
実際に `'a -> never` の操作に値を渡す場合は、`effects.rs` で送信時の表現を `PacketPort` に記録し、
腕で `packet_input` と `open_result` を通して復元する。組や関数のスロットを scalar の型制約へ接続しない。

`5` と `5b` はともに `(1, 2)`。[回帰テスト](../../crates/yu-core/tests/script_handlers.rs) は別名の act で、
組、record、`just 1`、関数、unit の通常終了と明示的な送信、および通常終了と送信の分岐を検査する。
組と整数を別々の腕で送って一つの値に合流させる例は引き続き未対応。任意の異なる表現の合流や再開可能な操作全般への拡張は含まない。

### 核での位置付けと検査

B は[統合設計](../design/2026-12-15-unified-inference.md) の `V_d` が関数値の返す計算にも作用し、
`[_]` がその境界で恒等となる規則による。`RecursiveForwarding.crossEdge_iff` は与えた一辺で保護後に
捕捉されない出現の重みが出口で元に戻ることを扱う。新鮮な境界で元の座標が 0 の場合と、
再帰で既存座標が −1 の場合は区別が要る。D は `PartialEvaluation.run` の `shallowHandle` が
通常の戻りと操作の腕を分けることに対応する。この核の操作の引数は `.atom` である。
Rust が具体化後に見つける境界と値の表現の対応は `RecursiveExecution.sound` からは導けない。
今回 Lean の変更や公理の再監査は行っていない。

上の release ビルド、probe 全 14 本、`examples/effect-hygiene` 全 3 本と `--print-roots` を再実行した。
上記の変更以外は初回修正版と同じ結果。型は `3`、`3b`、`3c` および表の派生例で `check --types` を実行した。

```sh
for f in "$P"/3*.yu; do "$Y" check --types "$f"; done
cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --test script_rows -- --test-threads=4
CARGO_BUILD_JOBS=5 cargo test --config profile.test.package.yu-syntax.opt-level=1 --no-fail-fast --locked -p yu-core --all-features --lib --tests -- --test-threads=4
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
```

行推論は 692 件成功。これを含む yu-core 全体は成功 1,741、失敗 0、無視 12。
整形、依存グラフ、workspace の検査も成功。初回と同様に全体テストで yu-syntax だけ opt-level=1 とした。
Wasm 実行と性能計測は行っていない。
