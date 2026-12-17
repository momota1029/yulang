# 高階の引数をもう一度呼ぶときの衛生性

[前回](2026-12-17-hygiene-correspondence.md)の続き。比較元は `a0f68e644`、修正は
`f4f8cda91` まで。根拠は [§5.3–5.5](../../spec/05-effects.md) と
[§10.3.4](../../spec/10-inference-core.md)。[統合設計](../design/2026-12-15-unified-inference.md) §6 のうち、
解決された境界列と関数の適用、復元、捕捉判定の対応を扱う。

## 二度の反変

```yulang
act ask:
    our get: () -> int
act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
our expose (f: _ -> [_] _) = run(30,40,f 0)
our read i = ask::get() * 100 + log::get()
our h (q: _ -> [ask] _) = q expose
our user() = h (\x -> x read)
say (run(7,8,user()))
```

`expose` を `q` に渡すときに一度、`read` をその `expose` に渡すときにもう一度、
矢印の入力側を通る。二度目には最初の境界の保護が戻る。内側の
`expose` が両方を許しても、`q` の許可にない `log` は外側に届く。

| q の許可 | 修正後の値 | user の公開型 |
|---|---:|---|
| 省略 | 708 | `() -> [ask, log] int` |
| `[ask]` | 3008 | `() -> [log] int` |
| `[log]` | 740 | `() -> [ask] int` |
| `[ask,log]`、`[_]` | 3040 | `() -> int` |

比較元ではいずれも 3040、`() -> int`。実行と推論が同時に間違うと、実行結果だけから要求を数えても発見できない。
そこで期待する捕捉先を入力の生成時に指定し、実行結果と、必要な行の包含を別々に検査する。
`h q f = q f` のように呼び出しで初めて `f` が関数だと分かる場合も検査する。
引数をそのまま返した後の適用と、返す前に呼ぶ経路は区別する。

もう一つの問題は、逆向きに渡した関数がさらに関数を返す場合に、
既存の逆向きの層が戻り値に伝わらなかったことだった。
[回帰テスト](../../crates/yu-core/tests/script_resumed_hygiene.rs)では、
複数の関数が一層ずつ元の handler を復元する場合と、別の境界が残る場合の両方を検査する。
同じ callback を二度呼ぶ例では、最初の要求を 30 で再開すると次は外の 7 に届く。
shallow handler のため合計は 37 になる。

## 証明した範囲

- [RustVisibility.selected_call](../../lean/Yulang/RustVisibility.lean) は
  [BoundarySelection](../../lean/Yulang/BoundarySelection.lean) と
  [SignedCallback.call](../../lean/Yulang/SignedCallback.lean) を結ぶ。
  生存する全境界と逆向きの層を持つ高階の関数への適用が、生成した選択述語で選んだ境界の
  入力と出力の変換に一致する。要求木も潜在する値も対象である。境界 ID ごとに許可が定まり、
  生存する Glob が全親を許すと仮定する。
- `RustVisibility.bypass_eq` は解決済みの二つの許可に関して、行の伝播で捕捉先を迂回する
  判定と、初期重みゼロの要求に対する捕捉可能性の否定が一致することを示す。
  逆向きの入力を含む一般の要求にこの真偽判定を適用しない。
- [PendingBarriers.frame_exact](../../lean/Yulang/PendingBarriers.lean) は
  現在または退避中の各フレームについて、選択した生存中の境界から設置時に無関係なものを除いても
  可視性と符号付きの作用が保存されることを示す。関数値の転送には元の列を用いる。
- [RestoredFrames](../../lean/Yulang/RestoredFrames.lean) は同一 ID を一回ずつ使う復元、
  退避済みのフレームを優先する順序、属性の保存と一意性の保存を扱う。
  [RestoredTransport.restore_exact](../../lean/Yulang/RestoredTransport.lean) は復元前後で、
  任意の符号付き要求と高階の値に対する残りの作用が等しいことを示す。
  相殺には対応する ID が必要であり、他の ID がより新しくてもよい。

[照合スクリプト](../../lean/check-visibility.sh)は実装が選んだ境界、各段で退避した許可、
入出力の変換、復元前後の履歴とフレーム列を採取する。復元では各 delimiter と
（許可、設置時のスコープ列）の組を入出力共通の表で番号にする。これにより、同じ handler で
許可だけが異なる場合や、順序の食い違いも区別できる。

未証明なのは、ソースからの ID・許可・履歴の構築、部分的な許可を持つ元のフレームの再判定、
関数を格納できる全データの走査、行グラフの辺と経路の選択、生成した Rust の実行意味、
VM 全体との対応である。§6 の定理全体や一般の Rust 推論器の健全性は引き続き未完了。

## 検証

[生成器](2026-12-17-signed-callbacks.py)は一種類の親で 429 件、二種類で 170 件の入力を作る。
これらは問題箇所を集中的に検査するための例である。固定集合の件数には含めない。

| 比較項目 | 比較元 | 修正後 |
|---|---:|---:|
| 期待する捕捉先と異なる実行結果 | 128 | 0 |
| 期待する外側の要求を含まない公開型 | 27 | 0 |
| その版の実行で観測した外側の要求を含まない公開型 | 0 | 0 |

修正後に公開型が観測より広い例は 228 件。行の上界と一度の実行で観測した集合は異なり得る。
F3 の `user: () -> [ask] int` は維持した。既存の手元の原稿 31 本は実行結果が比較元と一致した。

[固定入力](../../tools/census/runs.md)は `301c0cfdf` の spec、playground、移植を用いて
`--migrated` で両版を計測した。610 件すべてで出力ディレクトリ名を除く results.json の各項目が一致した。
型検査の成功は 312 件、診断は 298 件。主な診断は Unknown 127、InconsistentTypes 57、Syntax 43、
Unsupported 39、UnboundRoleRow 8、その他 24。意図した負例や文書断片も含む。

実行した主な検査は次のとおり。公開型の照合では `user` が閉じた整数の結果を持つことを確認し、
表示された effect の親の集合を比較した。任意の関数の公開型から行を読み取る検査ではない。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo build --release --locked -p yu-core --features syntax --bin yulang
cargo test --config profile.test.package.yu-syntax.opt-level=1 --no-fail-fast --locked -p yu-core --all-features --lib --tests -- --test-threads=4
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
python3 notes/verification/2026-12-17-signed-callbacks.py "${CARGO_TARGET_DIR:-target}/release/yulang" --lean
python3 notes/verification/2026-12-17-callback-crossings.py "${CARGO_TARGET_DIR:-target}/release/yulang" --lean
```

- 整形、依存グラフ、workspace と release ビルドが成功。yu-core の全機能を有効にした
  ライブラリとテストは成功 1,758 件、失敗 0 件、無視 12 件。
- Lean は 1,596 ジョブ、`--trust=0` での公理監査、既存の CI の実行例 14 本が成功。
  新たに監査した 53 定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  `check_collector_graphs` の生成物も `--trust=0 -DwarningAsError=true` で検査した。
- 599 件を照合スクリプトに渡したとき、組み込みの入力と合わせて重複を除いた等式 1,473 件が通過。
  前回の 220 件も成功し、その組では 364 件の等式が通過。手元の 31 本では 272 件。
  組ごとに重複を除いており、これらの数は合算しない。
- 反証の検査では、組み込みの入力から生成した等式の右辺だけを変えた。
  入力の正の境界を一つ消す、復元した二つのフレームを入れ替える、片方の属性 ID を変える、
  の三通りをそれぞれ Lean が拒否した。
- [専用 CI](../../.github/workflows/visibility.yml) はデバッグ版で 599 件と照合スクリプトを実行する。
  今回は Wasm、Y2 原文すべての再実行、速度の再計測を行っていない。
