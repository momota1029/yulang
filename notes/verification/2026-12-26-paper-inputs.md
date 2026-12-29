# 原稿内の整数入力と図・数式の事前計算

`3ffae1c649` から分けた `6f3134b34f` で検査。Linux x86-64、Rust 1.100.1。
[発行手順](../../apps/yumark-app/web/README.md)と
[自由入力の検査](2026-12-26-editable-paper.md)も参照。

## 何をまとめて計算するか

[標準ライブラリ](../../lib/std/mark/inputs.yu)の `slider` は整数の範囲を持つ。
`up_to` は上限を別の入力の現在値にする。`d` を 10 から 3 に下げると
`k` の範囲は 1〜3 になり、現在値 4 は 3 に収まる。初期値も同じ規則に従う。
選択肢をコマンド行で指定せず、同梱の組版器で `paper` を実行したときに展開する。
通常の組版と PDF は初期値の経路だけを評価する。

- `formula` と `layer` は既存の作用と継続を使う。`value` を読むたびに、
  既知の入力には同じ値を返し、新しい入力には許される整数ごとに継続を実行する。
  関数呼び出しや条件分岐を通っても、実際に読んだ入力が残る。`k` だけを読むときは
  上限の宣言に `d` が含まれていても `d` の現在値による分岐は要らない。
- [組み合わせの生成](../../crates/yu-core/examples/math_pdf/html/inputs/plan.rs)では、
  一つの数式セルや描画レイヤーの全置換箇所に同じ割り当てを使う。すでに読んだ子孫の
  値から下限、祖先の値から上限を絞る。同じセルで組版前の内容が一致すれば一回だけ組む。
  原稿の別の場所にある入力まで含めた直積は作らない。
- [組版](../../crates/yu-core/examples/math_pdf/html/inputs.rs)では、初期値以外も
  MathML と描画命令を検査し、固定の目盛りと可変の層の重なり順を保つ。
  [発行処理](../../apps/yumark-app/src/publish/paper/bounded.rs)で初期値の組版を
  HTML に置き、差分には選択用の木と残りの候補を収録する。
- [読者側の処理](../../apps/yumark-app/web/paper/bounded.js)は、最初の値の変更時に
  gzip を展開する。各部分で前回の経路が読んだ入力と変化した入力が重なるときだけ
  木をたどる。結果が同じなら DOM を残し、次の判定に使う読み取りの集合は更新する。
  全差分を用意した後にまとめて差し替える。展開中の連続操作は最後の要求を優先する。

入力は最大 32 個で端点は符号付き 32 ビット整数。読み取り経路上の分岐数の積と
セル内の組み合わせ数の上限はそれぞれ 65,536。セル単位で組版前の候補の合計は
重複分を含め 64 MiB まで。このほかに組版や圧縮用のメモリが必要になる。

## 原稿と出力量

```sh
work=$(mktemp -d)
cp apps/yumark-app/web/paper/projection.yu apps/yumark-app/web/paper/rectangle.yu "$work/"
logs=examples/config-file-text/latency
cp "$logs/interval.yu" "$logs/bins.yu" "$logs/a.txt" "$logs/b.txt" "$work/"
(
  cd "$work" || exit
  yulang run bins.yu -- a.txt b.txt > bins.txt
  for name in projection rectangle interval; do
    yulang check "$name.yu"
    yulang paper --strip-source "$name.yu" -o "$name.html"
    yulang run "$name.yu" -o "$name.pdf"
    mkdir -p "$name-external"
    yulang paper --strip-source --external-js "$name.yu" -o "$name-external/$name.html"
  done
)
```

表はバイト数。差分の gzip は HTML 中の `const data` を Base64 復号したもの。
初期値は各部分の候補数に含め、差分内では `null` 一つで元の要素を指す。

| 原稿 | 設定数 | 部分ごとの組版数 | 差分の gzip | HTML | PDF |
| --- | ---: | --- | ---: | ---: | ---: |
| [球面と立方体の影](../../apps/yumark-app/web/paper/projection.yu) | 135 | 曲線 15、階段 16、式 15 と 16 | 61,164 | 182,772 | 52,686 |
| [タイル](../../apps/yumark-app/web/paper/rectangle.yu) | 72 | 図 72、面積 39、周の長さ 17 | 4,886 | 43,262 | 23,129 |
| [応答時間の区間](../../examples/config-file-text/latency/interval.yu) | 5,050 | 下限と上限の印が各 100、件数 19、合計 108 | 17,163 | 66,739 | 36,133 |

共通の JS 本体は 5,712 バイト。各記事が HTML 一つで動き、Wasm を読み込まない。
外部 JS 版は次の大きさになった。HTML と JS を同じディレクトリに置く。
この版はページを開くと `defer` 付きで JS も取得し、値の初回変更時に候補を展開する。

| 原稿 | HTML | JS（データを含む） |
| --- | ---: | ---: |
| 球面と立方体の影 | 95,530 | 87,296 |
| タイル | 31,056 | 12,260 |
| 応答時間の区間 | 38,165 | 28,628 |

`pdfinfo` と `pdffonts` で A4 各 1 ページ、原ノ味明朝と Latin Modern Math の
サブセットと Unicode 対応表の埋め込みを確認した。ページ表示や入力後の所要時間は測っていない。

### 入力を別ファイルに置く場合

同じ球面の原稿を複製し、`use std::mark::inputs::*` を入口の原稿に残した。
子ファイルの [標準モジュールの読み込み](../../crates/yu-core/src/effect/nominal/syntax/modules/reexports.rs)には
既存の制約があり、子でも同じ `use` を書くと `Unknown("std")` になる。
`settings.yu` は親で読み込んだ関数を使う。

```yu
my base = slider "d" "次元 d" 2 16 10
our (dd,kk) = (base, up_to "k" "項数 k" 1 base 4)
pub use dd as dimension
pub use kk as terms
```

入口にある `my dimension = …` と `my terms = …` を次の二行に差し替えた。

```yu
mod settings;
use settings::{dimension,terms}
```

別の複製では、子の `our (dd,kk) = (10,4)` を `first` と `second` の名前で公開した。
子が定義する関数に `slider` と `up_to` と初期値二つを渡し、返った組を入口の
`my (dimension,terms)` で受けた。両方とも `yulang check` を通り、上記と同じコマンドで
生成した HTML と PDF が元の一ファイルの原稿から生成したものと `cmp` で一致した。

## 操作と照合

[リポジトリの検査](../../apps/yumark-app/web/check/bounded.rs)では、Chromium で
JavaScript 無効時の組版と通常の HTML、数式の選択、急な連続操作、範囲外の URL、
記事内リンク、戻る操作、外部 JS だけを許す配信を検査した。別の入力を読む分岐へ
移った時点では表示が同じで、その次の操作で初めて値が変わる場合も含めた。

手元の追加検査には Chromium 159.0.8154.58、Firefox 162.0.2、WebKitGTK 2.52.6 を使った。
3 ブラウザそれぞれで計 5,257 通りを照合したのは統合前のビルド。分割代入の変更を統合した後、
配布物で生成し直した 3 原稿の HTML と PDF が検査に使ったものとバイト単位で一致することを
確かめた。球面の照合用ページには、比較対象と検査用スクリプトも追加してある。

- 球面の 135 通りを、各組を指定して組んだ従来の原稿と照合した。描画の SVG、
  字形参照を輪郭で置き換えた数式の内容、MathML と選択用の文字列が一致した。
  立方体は 65,536 通りの符号列の各接頭辞を列挙し、球面の分布関数は三角置換で積分した。
  四乗の平均が等しい 5 組で、六乗の平均に差が出た。
- タイルは 72 通りすべてで図の線とラベル、面積、周の長さを照合した。
  `9×4` から `6×6` を直接選ぶと、面積 36 の要素を残し、周の長さが 26 から 24 に変わった。
- [ログ集計](../../examples/config-file-text/latency/bins.yu)は `fold_lines` と
  `~"GET /api/{name = ..} took :duration ms{ending = ..}"` を使う。2 ファイルから得た
  20 件を別に数え、`0 ≤ a ≤ b ≤ 99` の全 5,050 通りで 2 点の座標とラベル、
  件数と合計を照合した。41〜45 ms は 4 件で 168 ms。HTML と展開した差分には
  API パス、集計ファイル名、原稿の位置情報を検出しなかった。時間ごとの件数は復元できる。
- 別の原稿で子を先に読む式、条件付きの層、32 個目の入力、符号付き整数の両端、
  三段の上限と兄弟の入力を調べた。スライダーを動かしてすぐに本文の `#p3` に移っても
  遅延した URL 更新が移動先を上書きしないことも確認した。
- 球面の HTML の複製で、展開機能の欠如、gzip の途中切れ、切り替え先の式に
  対応する要素の識別子の欠落を別々に試した。3 ブラウザとも操作欄を隠し、元の図と
  式を保った。式の候補だけが不正な場合にも、先に用意した図だけを反映することはなかった。
- 空の範囲、分岐数の上限超過、同名で食い違う入力、許されない値を指す本文の例、
  33 個目の入力、32 ビットの下限未満と上限超過、不正な入力名、空白だけの表示名を試した。
  9 件とも発行に失敗し、出力先の既存の HTML は `cmp` で元のままだった。
- Chromium で幅 360・420・960 CSS ピクセルのときに横にはみ出さず、追加の取得は 0 件。
  既存の入力なしの 2 原稿を複製して旧版と比較し、HTML がそれぞれ 22,225 バイトと
  167,127 バイトで、`cmp` でも一致した。

## 核と検査範囲

[束縛](../../lean/Fresh/Binders.lean)の `Plan.linked_exact` は、検査に成功した束縛列を
宣言位置と名前の組で引いた結果を扱う。`4bf2ca1451` の非公開の分割代入で使う対応表を共用し、
`our` と `pub` の再公開、テストの抽出、CPS 実行にも各束縛の識別を保つようにした。
初期化が一回であること、別名、再公開、重複と反駁可能なパターンの拒否は実装側の回帰で調べた。

[入力の木](../../lean/Yulang/PaperInputs.lean)では、祖先と子孫の関係を与え、
入力の読み取りが解決された段階から扱う。`interval` は合法な割り当てが候補の範囲に
残ること、`compile_exact` と `joined_exact` は表を引いた結果と直接の評価の一致を示す。
`Table.select_agrees` は以前の経路の値が変わらないときに結果と経路の両方が一致すること、
`replay_exact` は合法な設定への任意の有限回の変更で、各回の結果が直接の評価と一致する
ことを示す。原稿からこの木への変換、Rust の処理、JS のビット表現や DOM 操作との対応は
形式化の対象外。

`lean/` で `lake build --wfail Fresh.Binders Yulang.ScreenPublication` を実行した。
両モジュールを読み込み、[Fresh の監査](../../lean/Fresh/Audit.lean)と
[Yulang の監査](../../lean/Audit.lean)の公理検査部分と当該の `#print axioms` を抜き出し、
`lake env lean --trust=0 -DwarningAsError=true LocalAudit.lean` で検査した。
Fresh 122 宣言、Yulang 251 宣言が各許可リスト内。追加した定理が使う公理は
`propext` と `Quot.sound` だった。Lean 全体のビルドと監査は未実施。

次の Bash コマンドで同じ範囲を検査できる。

```bash
(
  cd lean || exit
  lake build --wfail Fresh.Binders Yulang.ScreenPublication
  audit=$(mktemp -d)/LocalAudit.lean
  {
    echo 'import Fresh.Binders'
    echo 'import Yulang.ScreenPublication'
    sed -n '2,/^  logInfo m!"Checked /p' Fresh/Audit.lean
    sed -n '/^open Lean Elab Command in$/,/^  logInfo m!"Axiom allowlist passed/{p;/^  logInfo m!"Axiom allowlist passed/q;}' Audit.lean
    grep '^#print axioms Fresh\.Binders\.' Fresh/Audit.lean
    grep '^#print axioms Yulang\.ScreenPublication\.' Audit.lean
  } > "$audit"
  test "$(grep -c 'run_cmd do' "$audit")" = 2 || exit 1
  lake env lean --trust=0 -DwarningAsError=true "$audit"
)
```

## 実装の検査

開発ビルドで対象を再現する手順。`common` は下記の Bash 配列。フォントを `YUMARK_FONTS` に指定し、
`MATH_PDF` は未指定。主なテストは 1 スレッド、開発・テスト用のデバッグ情報と
インクリメンタルビルドを無効にして実行した。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0
export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=2
common=(--locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf)
cargo build "${common[@]}" --bin yulang --example math_pdf --bin yumark-app
export RUST_MIN_STACK=33554432
cargo test "${common[@]}" --no-fail-fast --test script_patterns --test script_reexports \
  --test script_modules --test script_imports --test script_aliases \
  --test cli_test_runner --test cli_repl -- --test-threads=1
cargo test "${common[@]}" --no-fail-fast --test cli_cps -- --test-threads=1 linked::
cargo test "${common[@]}" --test script_paper_inputs -- --test-threads=1
cargo test "${common[@]}" --no-fail-fast --example math_pdf --bin yumark-app \
  -- --test-threads=1 html:: publish::
cargo test "${common[@]}" --example math_pdf -- --ignored --test-threads=1 html::reader::tests::recompute
cargo test "${common[@]}" --test yumark_web -- --ignored --test-threads=1 bounded::
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

スクリプトと CLI の対象 284 件、`linked::` 27 件、入力 2 件、HTML と発行 42 件、
フォントを使う組み直し 1 件の計 356 件が通った。4 入力の親子・兄弟関係の検査では 93 通りの
合法な値を全 24 通りの読み取り順で照合した。別の検査では、入力ごとに 100 通りの値を
持つ独立した 10 個の式に対して、生成する候補は合計 1,000 個だった。
`bounded::` のブラウザ検査 3 件、整形・依存グラフ・ワークスペースの検査も成功した。
Rust の全テストは実行していない。

コールバックの作用検査が変わった後の `cea46ca41f` に、この作業の `6f3134b34f` までの差分を
一時インデックスで重ねた。結果は `git merge-tree --write-tree` で得た木
`8129a190d1` と一致した。そのコピーを別のビルド先でコンパイルし、次の 223 件が通った。
三つの HTML とログの集計表も `cmp` で一致した。配布物のビルド元は `6f3134b34f`。

```bash
cargo test "${common[@]}" --no-fail-fast --test script_paper_inputs --test script_patterns \
  --test script_reexports --test script_modules -- --test-threads=1
cargo test "${common[@]}" --test script_rows -- --test-threads=1 callback_parents::
```

## フォント同梱の配布物

`YUMARK_FONTS` は配布対象のフォントとライセンスのディレクトリ。
`CARGO_TARGET_DIR` は作業ごとに分けた絶対パス。ビルド時にホームディレクトリの
パスを置換した。以下はリポジトリのルートで行う再現用のコマンド。

```bash
export RUSTFLAGS="--remap-path-prefix=$HOME=/home"
cargo yumark-web
cargo yumark-paper
runtime="$CARGO_TARGET_DIR/wasm32-unknown-unknown/yumark-web/examples"
export YUMARK_WEB_RUNTIME="$runtime/yumark_web.wasm"
export YUMARK_PAPER_RUNTIME="$runtime/yumark_paper.wasm"
release=(--release --locked -j1 -p yu-core -p yulang-lsp -p yumark-app --features yu-core/syntax,yu-core/pdf)
cargo build "${release[@]}" --bin yulang --bin yulang-lsp --bin yumark-app --example math_pdf
cargo test "${release[@]}" --test yumark_web -- --ignored --test-threads=1
out=$(mktemp -d)
target=x86_64-unknown-linux-gnu
version=paper-6f3134b34f
scripts/package-release.sh --version "$version" --target "$target" \
  --binary "$CARGO_TARGET_DIR/release/yulang" --fonts "$YUMARK_FONTS" --out "$out"
tar -xzf "$out/yulang-with-fonts-$target.tar.gz" -C "$out"
dist="$out/yulang-with-fonts-$version-$target"
unset MATH_PDF YULANG_ROOT YUMARK_FONTS WIZER YUMARK_PAPER_RUNTIME YUMARK_WEB_RUNTIME
scripts/release/web-smoke.sh "$dist/bin/yulang" "$dist/share/yulang/examples"
YULANG_BIN="$dist/bin/yulang" bash "$dist/share/yulang/examples/config-file-text/latency/check.sh"
```

Linux x86-64 用のフォント同梱アーカイブは 90,095,796 バイト。展開後の四つの実行ファイルに対し、
`readelf --version-info` で参照する glibc のバージョンを調べた。`yulang` と `math_pdf` では
最大 `GLIBC_2.43`、`yumark-app` と `yulang-lsp` では最大 `GLIBC_2.39`。
フォントのライセンスを同梱し、この環境で `ldd` に未解決のライブラリはなかった。
他の OS と古い glibc での動作は未検査。
`math_pdf` のビルドでは未使用の `spec`、`Dimensions`、`dimensions` への警告が 3 件出た。

リポジトリ外に原稿を移し、`PATH` を空のディレクトリに向け、`YULANG_CACHE=off` として
展開先の `bin/yulang` を絶対パスで実行した。3 原稿の型検査、HTML・PDF・外部 JS 版の生成が成功し、
外部スクリプトを埋め戻した場合も HTML 一枚の版と一致した。外部 JS 版は Chromium でも
操作を確かめた。ログのパス、ファイル名、順序、改行形式、末尾の改行の有無を変えても、
集計表と区間選択の HTML は変わらなかった。集計表の合計欄を 1 増やした場合は発行を拒否し、
出力先の HTML は変わらなかった。同梱の `check.sh` でも全 101 個の下限を直接集計と照合した。
`scripts/release/web-smoke.sh` は開発ツールなしでの発行に成功した。
リリースビルドでの `yumark_web` 14 件も通った。上記の `bounded::` 3 件に加え、
従来の自由入力、事前計算と Wasm での再計算、JS の外部化、一般のアプリの発行も含む。
