# 戻った関数と継続から見える handler

2026-12-17。基準は `main` の `2d06b38be`。ローカルの依頼
`notes/handoff/2026-12-17-hygiene-repair-2.md` に対する検証。
[前回の記録](2026-12-17-hygiene-repair.md) の A〜D も再検査した。
再現原稿は手元の `notes/verification/2026-12-17-hygiene-probe{,-2}/` にあり、
[通常の回帰テスト](../../crates/yu-core/tests/script_resumed_hygiene.rs) はこのディレクトリに依存しない。

## 原因と規則

§5.3–5.4 に従い、引数が境界を越えたことと、各 handler がどの境界の内側で
設置されたかを区別する。以下の実装パスは `crates/yu-core/src/effect/nominal/syntax/script/` からの相対位置。

- **E**　引数を渡した時点の可視性が閉包の中に残り、束縛後の `catch` はその時点で未設置だったため、先に `catch` を置く直書きの場合だけ捕捉できた。
- **F**　裸の継続を再開するたび、捕捉元より後の命令位置にある handler を一律に保護の内側と見なしていた。
- **G**　再開する腕の可視性で、継続内の別の関数が元から見ていた handler まで隠していた。

E と F は保護の及ぶ範囲を同じ規則で直す。G は元の出現を上書きする別の原因で、
G の変更だけでは F の出力が変わらないことも確認した。

### E　呼び出しと設置

`apply.rs`、`flow.rs`、`effects/state.rs` と `effects/callback.rs` の
`Visibility` は、既存の引数通過番号を関数の環境と設置時の handler に保持する。
戻った関数を呼ぶと、呼び出し元の既設の handler を保ったまま、捕捉した引数の境界に再び入る。
`Window::visible` は各境界の許可を、その内側で設置された handler に適用する。
呼び出し元で新しく包んだ `catch` は外側、返された関数の本体で設置する `catch` は内側になる。
`effects/callback/routing.rs` では同じ境界を使う再帰の辺で、
その境界単独の許可と累積の許可をともに狭める。関数内で保護を消してしまうと後者が横取りする。通常の仮引数の範囲を持たない
operation の引数や再帰の設置については従来の許可を維持する。

前回の 3b も、対象となる callback 自身がその境界を通ったかで決まる。
u1、u2、u7 では `expose` を運んでも `cb` に別の保護は掛からず、内側で捕捉して
`outer` を返す。u3、u4、u5、u6、u8、u9 では `cb` 自身も先に越えた境界があり、
`expose` の許可ではその保護は解除されず、外側に届いて `7` となる。

### F と G　元からある handler と再開時に加わる handler

`effects/reply.rs` の `Shot::route` は元の外側に対する出現ごとの制限を保つ。
開始命令の位置は再開で加わった区間を列挙するために使う。この区間の handler には、
再開位置の許可を適用する。さらに、捕捉元から隠れていた要求について、保護した引数の
番号と handler の設置時の番号が重なればその handler を隠す。
仮引数の由来を持たない制限は従来どおり区間全体に及ぶ。
静的な計算と VM の両方が `recursive/branch/vm/handlers.rs` の
`Intervening::blocks` を使う。再設置の経路は従来どおり元の可視性を復元する。

`effects/graph/origin.rs`、`effects/late.rs`、`effects/tail/invoke.rs` では
同じ operation でも保護の由来が違う出現を区別する。共有した手続きの本体は
実引数が決まる前に生成するので、`effects/shared.rs` と VM の `Invoke` で
呼び出しごとに保護を足す。ここを通る多相な `our read (x: 'a): int = ask::get() * 100`
を渡すと、この追加前は `501`、追加後は `701` になった。

F3 では、元の捕捉位置と、返した継続の使用位置とで同じ後続の要求を二重に数える問題もあった。
`effects/graph.rs` の `record_suspended` が、網羅的な捕捉を通らずには到達できない
命令位置を求める。`effects.rs` で最初に到達可能な捕捉の全 operation について
保存した継続の後続を再開位置へ転記できたとき、閉じた実行の検査では元の位置での重複を除く。
再開ごとの検査は残す。継続の破棄、捕捉を迂回する経路、再設置を含む場合の保守的な検査も残す。
公開スキームを推論する別の行グラフは今回変更していない。F3 の `user` は実行すると
内側で全要求が捕捉されるが、`check --types` は依然 `() -> [ask] int` を出す。

## 核との対応

[統合設計](../design/2026-12-15-unified-inference.md) の関数の変換は
[OperationalTransport.value](../../lean/Yulang/OperationalTransport.lean) の
`.arrow` で引数の計算を逆向きに、結果の要求と返す値を順向きに運ぶ。
[OperationalTransportExamples](../../lean/Yulang/OperationalTransportExamples.lean) では
保護された組の関数の要求を内側の handler は捕捉できない。同じ座標と許可で戻りに
`.release` を施すと、後から外側で呼び出す関数の要求は元どおり捕捉できる。
実際に次の検算を一時ファイルに置き、`lean/` から `lake env lean --trust=0` で実行した。

```lean
import Yulang.OperationalTransportExamples
open Yulang.OperationalTransportExamples
#print axioms Yulang.OperationalTransport.tree_opposite
#print axioms protectedPair_callback_is_not_captured
#print axioms matching_release_restores_caller
#print axioms returned_pair_roundtrip_restores_callback
open Yulang.Directed Yulang.OperationalTransport Yulang.OperationalTyping
theorem caller_sees_returned_callback :
    outer (invokePair (tree 0 allowNone PairShape .release protectedPair)) =
      .pure (7 : Nat) := by
  rw [returned_pair_roundtrip_restores_callback]
  rfl
#print axioms caller_sees_returned_callback
```

`tree_opposite`、`returned_pair_roundtrip_restores_callback` と上の検算の
公理は `propext` と `Quot.sound`、残りの二つは `propext` のみ。

[PartialEvaluation.run](../../lean/Yulang/PartialEvaluation.lean) の
`.boundary` 自体は `mapRequests` を使い、`.pure` が返す関数に手を加えない。
一方、上の検算では高階の値の変換を明示的に挿入した。Rust の境界番号と設置時の範囲は
このうち仮引数による保護を扱う実装である。任意の符号付き重みとの対応、ソースからの
変換の挿入、保存した継続の到達可能性判定と VM の一致は未証明。§6 全体の証明範囲は変わらない。

## 実行と照合

`cargo build --locked --release -p yu-core --features syntax --bin yulang` の後、
基準版と修正版で各ファイルを `timeout 8 "$M" run "$f"` で実行した。
`M` は各ビルドの release 版 `yulang`。二回目の17本は各原稿の期待値と照合した。

| 原稿 | 基準版 | 修正版 |
| --- | --- | --- |
| e1, e2, e3 | Unhandled | 9 |
| e1b | 9 | 9 |
| e4 | 7 | 9 |
| e5 | Unhandled | 1 |
| e6 | 77 | 1077 |
| e7 | 701 | 701 |
| f1 | 501 | 701 |
| f2 | 77 | 1077 |
| f3 | Unhandled | 501 |
| g1, g2 | 105 | 10055 |
| g1b | 10050 | 10050 |
| g1c | 10055 | 10055 |
| g3 | 106 | 10056 |
| g4 | 101 | 10051 |

前回の14本の標準出力は基準版と一致した。1, 1b〜1f は順に
`501`、`77`、`501`、`501`、`none`、`none`、2 は `1` と `end`。
3 は `7`、3b は上記のとおり、3c は `[7, a]`、4 と 4b はともに `501`、
5 と 5b はともに `(1, 2)`。
`"$M" check --types "$Q"/3b*`（`Q` は一回目の原稿ディレクトリ）の出力も全行一致し、
u1、u2、u7 は `() -> str`、残りは `() -> int | str`。

追加の検査では、同じ関数を別の handler の下で二度呼んで `9` と `10`、
束縛を省いて `9`、同じ継続を二度使って `701` と `802` を得た。二度目だけ
handler がない場合と、継続を一度も使わない場合の `Unhandled` も検査した。
一つの継続の中に、外から持ち込んだ `h` と中で作った `j` があり、
両方が同じ `get` を送る例では、外が `h` に 5、内が `j` に 7 を返し、
`1 + 5 * 100 + 7 * 10 = 571`。返した関数をさらに別の関数へ渡した場合も、
許可なしでは `7`、`[_]` なら `9`、直接包むと `9` を得た。

```sh
cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --test script_resumed_hygiene --test script_escape --test script_suffix
cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --test script_rows --lib callback_routes
CARGO_BUILD_JOBS=5 timeout 650 cargo test --config profile.test.package.yu-syntax.opt-level=1 --no-fail-fast --locked -p yu-core --all-features --lib --tests -- --test-threads=4
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
```

対象の3テストは 10 + 16 + 17 件成功。最初の全体検査で再帰の引数入れ替え
4 件と同じ経路の証明用照合 1 件が失敗した。再帰の辺で累積の許可だけを変更し、
個々の境界の許可を更新していなかったため、いったん失った許可が復活していた。
前述の修正後、`callback_routes` の20件と全体の再検査に成功した。後者は
100 ターゲットで 1,748 件成功、失敗 0 件、無視指定 12 件。
release 版でも再度31本と 3b の公開型を照合した。
整形、依存グラフ、ワークスペースの検査も成功。
Wasm での実行、Lean 全体の再ビルド、census、速度の比較は行っていない。
