# 書体の数値列を編集後も再利用する

2026-12-19。[数式と図表を参照する論文](../../../examples/yumark_packages/main.yu)を
`450f9229fc` と `1c8e584adb` で比較した。前者には[引数の再利用と十進数の一括変換](../2026-12-19-yumark-metrics.md)
が入っている。後者では数値列が同じときに変換結果も再利用する。

## 何を保持するか

[VM の組み込み関数のキャッシュ](../../../crates/yu-core/src/recursive/branch/vm/primitive/memo.rs)に、
標準ライブラリ内部の `str_decimals` の成功結果を1件置く。入力は数値列の各文字列で、
数式中の文字を計測した `--mtext` の引数や、数値列を切り出した元のリストは保持しない。
項目数、順序、区切り、各文字列が一致する場合だけ、変換済みの不変リストを返す。
同じ文字列を共有していれば内容の比較を省ける。照合は項目数と比較したバイト数の和に比例する。

キャッシュの上限は4,096項目、1項目32バイト。文字列本体は合計最大128 KiBで、
別に文字列への参照と整数リストを保持する。上限を超える場合も全件を変換する。
上限超過、空列、不正な項目では前回の結果を破棄する。単発実行や再入時は従来どおり変換する。
ホストの許可、VM の書込み前の退避、書体のオフセットの検査は毎回行う。

[ScriptBatches.reuse_fields_exact](../../../lean/Yulang/ScriptBatches.lean) は、
保存したキーの全項目が保存値へ変換できたという前提で、現在の非空入力に対する再利用または
再計算の結果が逐次変換と一致することを示す。公理は `propext` と `Quot.sound`。
Rust の実装と核の対応やメモリ管理はこの補題の範囲外である。

## 結果

Linux、Node v26.14.0、Chromium 159.0.8154.58、rustc 1.100.1、wasm-bindgen 0.2.130。
release の Wasm と Wizer を使用した。二つの計測は計2起動、ビルドと正しさの検査を除き計6秒以内。

### 二ページの論文の数式を編集する

両版をオフラインの同じ Chromium で開いた。表示域は 940 × 780、言語は ja-JP。
[子原稿](../../../examples/yumark_packages/method.yu)で `sqrt(3^2+4^2)` を
`sqrt(4^2+3^2)` に替え、元に戻した。予熱1組の後、先後を交替して3組。各版6回の
中央値と範囲を ms で示す。最後の2行は入力からの経過時間である。

| 区間 | 変更前 | 変更後 |
|---|---:|---:|
| コンパイル | 3.15 (2.9–3.7) | 2.95 (2.9–3.1) |
| 引数準備と VM | 7.75 (6.7–8.6) | 7.60 (6.8–8.8) |
| 組版 | 0.50 (0.4–0.7) | 0.40 (0.3–0.6) |
| Canvas 更新まで | 15.35 (13.4–17.7) | 15.05 (13.1–16.1) |
| 更新後の第2フレームまで | 33.75 (31.0–48.0) | 36.45 (30.6–46.5) |

編集全体の速度差はばらつきの範囲にある。Wasm 本体は 28,173,428 → 28,180,007 バイト、
圧縮して書体などと同梱した単一 HTML は 21,543,095 → 21,539,231 バイト。
初回起動、長い原稿、別ブラウザでの速度は今回測っていない。

### 十進変換だけを比較する

キャッシュ照合の費用に見合うかを判断するため、同じ Wasm 内で `Call::execute` の
キャッシュなしと再利用ありを比較した。Node で見本の STIX Two Math から作った
1,546個の文字列を同じリストから読み、毎回出力スロットを空に戻した。
128回の平均を1標本とし、予熱1組の後に先後を交替して3組測った。

| 条件 | 1列あたりの中央値と範囲（µs） |
|---|---:|
| 毎回変換 | 23.09 (16.72–23.66) |
| 照合して再利用 | 1.14 (1.14–2.07) |

同じ入力での変換と結果の作り直しを省けるため採用した。節約できるのはこの条件で
1列あたり約 0.022 ms である。原稿全体の VM 実行や表示までの差をこの変更に帰属できない。
次は原稿の実行で繰り返す処理と、描画後のフレーム待ちを分けて調べる。

## 正しさと再現手順

- 値の順序、区切り、符号、末尾の変更、上限の前後、同じ不正値の繰り返しを検査した。
  1,546項目の模擬表では数式中の文字だけを替えても再利用し、末尾の不正値を直すと復帰した。
  各回の結果と出力をキャッシュなしで同じコードを実行した結果と照合した。
- 数式変更・復元時の描画命令と原稿位置は前の版および一括実行と一致した。通常の見本で
  古い応答の破棄、エラー復帰、倍率変更、原稿への移動も検査した。ネイティブの一括実行、
  セッションの初回と再実行の HTML と PDF は変更前とバイト単位で一致した。
- Rust は対象207件成功。`script_incremental` の計測1件は既定どおり無効。
  全ワークスペースのテストと Lean 全体のビルド・公理監査は未実施。

[前回と同じ前提](../2026-12-19-yumark-packages.md#再現手順)でルートから実行する。
実測時の比較元は保存済みの単一 HTML。[変換の計測](probe.sh)は一時ディレクトリに
HEAD を展開し、その中だけに計測用の関数を追加する。最初の数は項目数、以降は
毎回変換、再利用の順で3組の µs を出力する。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=4
export CARGO_TARGET_DIR="$PWD/target/yumark-column-check"
export CHROMIUM="$(command -v chromium)"
s=web/playground/scripts
base=$(mktemp -d "$HOME/yu-column-base.XXXXXXXX")
git worktree add --detach "$base/tree" 450f9229fc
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
sh notes/verification/2026-12-19-yumark-column/probe.sh
sh "$s/build-preview.sh" --precompile
timeout 85 node "$s/check-preview.mjs" "file://$CARGO_TARGET_DIR/yumark-preview.html"

cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'branch::vm::' 'syntax::script::document::' --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --test script_text --test yumark_chapters \
  --test script_handlers --test script_incremental --test script_lists --test script_list_ports \
  -- --test-threads=3
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/yumark_packages.py "$CARGO_TARGET_DIR/debug/examples/math_pdf"
(
  cd lean
  lake build --wfail Yulang.ScriptBatches
  audit="$CARGO_TARGET_DIR/AuditBatch.lean"
  echo 'import Yulang.ScriptBatches' > "$audit"
  grep -E '^#print axioms Yulang\.(PrimitiveMemo\.replay|ScriptBatches\.(readFields_exact|nonempty_batch_exact|reuse_fields_exact))' Audit.lean >> "$audit"
  lake env lean --trust=0 "$audit"
)
```
