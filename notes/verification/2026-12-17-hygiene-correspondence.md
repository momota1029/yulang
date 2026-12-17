# 返り値の衛生性と F3 の行

2026-12-17。[前回の検査](2026-12-17-hygiene-repair-2.md) の続き。
比較元は `3b9e5f726`。意味は [§5.3–5.5](../../spec/05-effects.md)、
[§10.3.4 と §10.5](../../spec/10-inference-core.md) に従う。
[統合設計](../design/2026-12-15-unified-inference.md) §6 のうち、
解決後の境界と継続の対応を検証する。公開型の推論規則は変更していない。

## F3 で同じ型の関数を差し替える

```yulang
act ask:
    our get: () -> int
our g h = catch (ask::get() + h 0):
    ask::get(), k -> k
    v -> \_ -> v
our read (x:int):int = ask::get() * 100
our user() =
    my k = g read
    catch (k 1): ask::get(), k2 -> k2 5
```

`read` を差し替えても `read: int -> [ask] int`、`user: () -> [ask] int`。
`g` も含めて公開型が一致することを[回帰テスト](../../crates/yu-core/tests/script_resumed_hygiene.rs)で検査する。

| read の本体 | say user() | 外側でさらに一回だけ 7 を返して再開 |
| --- | --- | --- |
| `ask::get() * 100` | 501 | 501 |
| `ask::get() * 100 + ask::get()` | Unhandled | 508 |

最初の要求に対する `k 1` で `read` を呼ぶ。そこで一度 `5` を返すと、
浅い handler は外れる。もう一度 `get` があれば外側の handler が必要になる。
この差は `k2` の使用回数からは分からない。どちらも一回しか使わない。
閉じた実行経路で未処理要求を検出することと、同じ型の値すべてに対する上界は別々に検査する。

[OrderedCapture](../../lean/Yulang/OrderedCapture.lean) の `row_only_iff` は、
合法な固定応答を一度渡して再開し、通常の戻りをそのまま返す handler について、
結果述語が空でない入力型の全計算を対象にする。出力が健全である必要十分条件は、
通常の結果をすべて許し、かつ入力行で payload を実現できる全出現を残すこと。
可視な要求は二度送れ、保護された要求は一度でも通過する。
`checker_keeps_key` は入力行と出力行の任意の関係にこれを適用する。
この結論は途中で再開を捨てる腕や、処理を再設置する handler には適用しない。

`return_continuation` と `capture_then_resume` は厳格な先頭の要求と、
後続の可視な要求が経路ごとに高々一回という追加条件を使える場合を扱う。
後者は現在の行型から導けない。これらの補題を根拠に構文ごとに公開型を変えることはしない。

## どの境界を取り消すか

`delay f x = f` を部分適用してから残りの引数を渡すと、以前に閉じた仮引数の境界に
もう一度入ることがある。単に今回発行した番号より新しい窓だけを取り除くと、
返した関数に古い保護が残る。`Visibility::returning_to` は呼び出し元から増えた
スコープの列も使う。戻り先で生きている窓に会ったら、その後ろは触らない。

逆に、外から渡された関数 `q` から返った関数には `q` の保護が必要になる。
`q` にこちらから渡した関数が戻ってきたときは、同じ境界を逆向きに通った分だけ相殺する。
`Callback::transfer` は引数の逆向きの通過を列に記録し、戻りには逆順で一つずつ照合する。
渡した関数を返り値のクロージャが呼ぶ場合には `Callback::body` が一致する分だけ
一時的に見えなくなった呼び出し元の handler を復元する。引数自身の制限はその後も効く。

内側で 30、外側で 7 を返すテストでは、`q read` が外由来の `read` を返せば 7、
引数をそのまま返せば 30、引数の呼び出しに自分の要求を足すラムダなら 37。
同じ record の二つの field に別経路の関数を置いた例は 3007 になる。

## 証明と実装の接点

- [ReturnedVisibility](../../lean/Yulang/ReturnedVisibility.lean) の `balance` は任意の符号の初期重みを扱う。
  `window_exact` と `route_exact` は生の要求から出発し、可視性を符号付きの境界経路で特徴付ける。
  `pop_cancel` は連続する接頭辞だけを解除する。`Transfer.call` は番号ごとに許可が固定された
  任意長の列で、引数と戻り値の変換を `OperationalTransport.value` に接続する。
  `Transfer.restore_exact` は同じ番号の重複も消費し、取り消した分の符号付き変換が
  要求と値の両方で相殺されることを示す。
- [RustVisibility](../../lean/Yulang/RustVisibility.lean) は四つの判定を同じ式から
  Lean で評価し、[Rust の関数](../../crates/yu-core/src/recursive/branch/vm/handlers/visibility.rs)として生成する。
  `dispatch_eq` は一つの生の要求について、候補を内側から走査した結果が
  `RecursiveForwarding.through` と一致することを示す。対象は解決済みの候補列で、
  通常終了を恒等とする。候補の長さ、操作の腕、後続の継続の長さに試験用の上限は置かない。
- Lean CI では生成した Rust とリポジトリのファイルをバイト単位で照合する。
  意図して再生成する場合は `lean/` で `lake env lean --trust=0 --run RunRustVisibility.lean --write` を使う。
- [照合スクリプト](../../lean/check-visibility.sh) は通常のコンパイラから
  `Window::visible`、`Shot::route`、引数と返り値の通過、復元時の列を採取し、
  実行時の VM から `Intervening::blocks` を採取する。数値・真偽・リストを Lean に渡し、
  各結果との等式をカーネルで検査する。追加の原稿はコンパイルだけを行う。

Rust の構文出力器と rustc、ソースからの ID と許可の割当、各経路と実行時フレームの選択、
`fields_mut` の走査範囲、任意のガードや専用の handler、間接呼び出しを含む VM 全体の
正当性はここでは証明していない。§6 の一般の Rust 推論器との対応は引き続き未完了。

## 検査結果

`cddf76178` の上に変更を載せて検査した。先行する二件は検査中に origin/main でも公開された。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo build --locked --release -p yu-core --features syntax --bin yulang
cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --lib --tests -- --test-threads=4
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
lean/check-visibility.sh
python3 notes/verification/2026-12-17-callback-crossings.py "${CARGO_TARGET_DIR:-target}/release/yulang" --lean
```

- 整形、依存グラフ、workspace、release ビルドは成功。yu-core は成功 1,755、失敗 0、無視 12。
  検査専用の観測点を追加後、ライブラリの 148 件を再実行して成功。
- Lean は 1,591 ジョブのビルドと `--trust=0` での監査に成功。
  新たに監査した 44 件の依存公理は `propext`、`Quot.sound`、`Classical.choice` の範囲内。
  `row_only_iff` と `checker_keeps_key` は `propext` のみ。
  [Lean CI](../../.github/workflows/lean.yml) の 14 個の実行入口も通過。
- 手元の既存の衛生性の原稿 14 + 17 本の release 実行結果は比較元と一致した。
  [生成器](2026-12-17-callback-crossings.py) の 4 種類の関数定義、11 経路、5 呼び出し方で
  全 220 本が期待どおり。外側で 7 を返すもの 140、内側で 30 を返すもの 80。
- 既存の 31 本と生成した 220 本をまとめて追加のコンパイル入力にした。
  組み込みの試験と合わせて重複を除くと、窓 178、継続 6、VM の遮断 2、
  引数 11、戻り値 5、復元 8 の計 210 件の等式に成功した。
  反証用に `checkBlock [1] [1]` の結果だけを false に書き換えた一時ファイルは Lean が拒否した。
  これは個々の実行の証明書の検査であり、入力を任意に量化した部分は上に記した定理の範囲に限る。
- 今回は Wasm での実行、固定 610 件の再集計と性能測定を行っていない。
