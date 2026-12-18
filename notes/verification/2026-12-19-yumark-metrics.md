# Yumark の数式編集時に繰り返す書体データの処理

2026-12-19。[標準パッケージの見本](../../examples/yumark_packages/main.yu)を使い、
`a6614253fa` と、引数の再利用と十進変換を入れた `ea2cee1b80` 相当の版を比べた。
[前回の計測](2026-12-19-yumark-packages.md)と同じ二ページの原稿で、今回は両方とも
事前コンパイルし、編集後にセッションを再利用した。

## どの処理を減らしたか

- VM が `args::get()` を要求するたびにホストの許可を確かめる。許可後に引数の個数、
  順序、各文字列を比較する。空文字や文字列の境界も含めて一致すれば、前回の不変な
  リストをそのまま返す。比較は最悪で引数の個数と総バイト数の和に比例する。
  再利用するコンパイル結果ごとに1件、4,096項目かつ文字列合計128 KiBまでを保持する。
  上限はキャッシュにだけ適用する。大きい引数は全件を渡し、前の項目も破棄する。
  単発実行と同じスクリプトへの再入時にはこのキャッシュを使わない。
- [typeset](../../lib/std/yumark/typeset.yu) が書体の数値を一つずつ変換してリストを
  連結していた。標準ライブラリ内部の `builtin::str_decimals` で入力順に一つの配列へ
  書き込む。数値の変換は毎回行う。通常の短い整数では全桁数と項目数の和に比例し、
  大きな整数には多倍長変換の費用が加わる。公開の単一値変換と同じ処理を使う。
  原稿や子モジュールからは、標準モジュールを開いてもこの名前を解決できない。
- 34項目に満たないヘッダの検査を従来どおり先に行う。非空の列を変換し、不正な項目が
  一つでもあれば途中の結果を捨てて空リストを返す。呼び出し側が `invalid metric` を出す。

[Lean の核](../../lean/Yulang/ScriptBatches.lean)では任意の各項目の変換
`A → Option B` に対し、左から1個ずつ末尾に追加する計算と `mapM` の結果の一致を
`readFields_exact` で示した。非空入力で失敗を空リストに置き換えてから判定しても
同じ結果になることを `nonempty_batch_exact` で示した。両補題の公理は
`propext` と `Quot.sound`。個々の十進変換、ホストの許可、Rust の VM と核の対応は
この証明の範囲外である。

## 編集時の時間

Linux、Chromium 159.0.8154.58、Node v26.14.0、rustc 1.100.1、wasm-bindgen 0.2.130。
Wasm は release でビルドした。ネットワークを切った同じ Chromium の別コンテキストで
両方の単一 HTML を開き、書体とワーカーを保持した。表示域は 940 × 780、言語は ja-JP。
[子原稿](../../examples/yumark_packages/method.yu)の `sqrt(3^2+4^2)` を
`sqrt(4^2+3^2)` に変更してから元に戻す。予熱1組の後、先後を交替して3組測った。
各版の変更3回と復元3回を合わせた中央値と範囲を ms で示す。最後の2行は入力イベントからの経過時間。

| 区間 | 変更前 | 変更後 |
|---|---:|---:|
| コンパイル | 3.35 (3.0–4.5) | 3.10 (3.0–3.4) |
| 引数準備と VM 実行 | 9.55 (8.9–10.5) | 7.85 (7.6–8.8) |
| 組版 | 0.55 (0.4–1.5) | 0.55 (0.4–0.6) |
| Canvas 更新まで | 17.15 (16.3–18.5) | 15.90 (14.6–16.4) |
| 更新後の第2フレームまで | 45.15 (43.1–48.1) | 42.05 (31.0–45.5) |

引数準備と VM は対応する6回すべてで短く、中央値は 17.8% 短縮した。二つの変更の
個別の寄与は測っていない。第2フレームまでの時間は範囲が重なり、短縮を断定できない。
長い原稿、別のブラウザ、初回起動への影響も未測定。計測は V8 のサンプリングによる
実行箇所の調査2起動と Chromium での比較1起動で、ビルドと正しさの検査を除き計20秒以内。

Wasm 本体は 28,166,178 → 28,173,428 バイト、計測した単一 HTML は
21,522,187 → 21,543,111 バイト。整形とテスト追加後に再ビルドした単一 HTML は
21,543,095 バイトだった。再ビルド版でも計測版と編集前後の紙面・原稿位置が一致した。

## 正しさの検査

両版で全ページの描画命令と原稿位置を比較し、復元時には初回の結果とも照合した。
変更後の版でコンパイラと段落キャッシュをリセットし、変更・復元のどちらも一括実行と
一致した。通常の見本でも原稿位置、エラー復帰、古い応答の破棄、拡大縮小を検査した。

ネイティブの一括実行、セッション初回と再実行の HTML（12,681 バイト）と
PDF（55,092 バイト）は変更前の出力とバイト単位で一致した。PDF の原稿位置も
一括実行と再実行で一致した。リンク11個と参照エラーからの復帰を検査した。
Rust では下記の対象で計1,063件成功。末尾の数値を `+0` → `３` → `-000` と変えた
ときの失敗と復帰、同じ引数でもホストが未対応なら失敗することを含む。
ワークスペース全体のテストと Lean 全体のビルド・公理監査は行っていない。

## 再現手順

[前回の実行環境](2026-12-19-yumark-packages.md#再現手順)を使い、ルートで実行する。
比較の第1引数は変更後、第2引数は変更前。実測時は変更前のビルドを保存して使った。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=4
export CARGO_TARGET_DIR="$PWD/target/yumark-metrics-check"
export CHROMIUM="$(command -v chromium)"
s=web/playground/scripts
base=$(mktemp -d "$HOME/yu-vm-base.XXXXXXXX")
git worktree add --detach "$base/tree" a6614253fa
(
  cd "$base/tree" && npm ci --prefix web/playground &&
  CARGO_TARGET_DIR="$base/target" sh "$s/build-preview.sh" --packages
)
npm ci --prefix web/playground
sh "$s/build-preview.sh" --packages
time timeout 65 node "$s/check-preview-packages.mjs" \
  "$CARGO_TARGET_DIR/yumark-packages.html" "$base/target/yumark-packages.html" \
  --compare-edits > "$CARGO_TARGET_DIR/edits.json"
git worktree remove "$base/tree"
sh "$s/build-preview.sh" --precompile
timeout 85 node "$s/check-preview.mjs" "file://$CARGO_TARGET_DIR/yumark-preview.html"

cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'branch::vm::' 'syntax::script::document::' --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --test script_text \
  --test yumark_chapters --test script_handlers --test script_lists --test script_list_ports \
  --test script_ambient --test script_imports --test script_modules --test fold \
  --test script_rows -- --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --test cli_input -- script_arguments --test-threads=2
cargo build --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
python3 -B tools/census/yumark_packages.py "$CARGO_TARGET_DIR/debug/examples/math_pdf"
(
  cd lean
  lake build --wfail Yulang.ScriptBatches
  audit="$CARGO_TARGET_DIR/AuditBatch.lean"
  echo 'import Yulang.ScriptBatches' > "$audit"
  grep -E '^#print axioms Yulang\.(PrimitiveMemo\.replay|ScriptBatches\.(readFields_exact|nonempty_batch_exact))' Audit.lean >> "$audit"
  lake env lean --trust=0 "$audit"
)
```
