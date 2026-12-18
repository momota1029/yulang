# 二ページの原稿で VM の確保を減らす

2026-12-18。基準は公開した `73f3059967`、比較対象の実装は `5c05b7a8f4`。
[計画](../plan/yumark.md)と[設計と核の対応](../design/yumark-typesetting.md#書体の寸法と-vm-の一時領域試作2026-12-18)を参照。
書体の数値変換、リストの反復、レジスタと捕捉値の確保を見直した。
単一 HTML は 21,843,975 → 21,782,719 バイト。どちらも同じ環境で作り直した。

## オフラインの Wasm

二ページの見本の「方法」で `1^2+` を `1^3+` に変更、復元、再変更する。
各版一組の予熱後、先後を交替して五組。各組は新しいブラウザコンテキストで三編集を続けて行う。
各版 15 編集の中央値と最小〜最大を ms で示す。独立した 15 組ではない。

| 区間 | 通常の起動で変更前 → 変更後 | CPU を限定して変更前 → 変更後 |
| --- | --- | --- |
| コンパイル | 3.9（3.3〜6.7）→ 4.5（3.5〜5.4） | 4.3（3.6〜5.6）→ 4.3（3.5〜5.4） |
| 引数準備と VM 実行 | 12.9（11.4〜25.1）→ 12.4（10.2〜21.6） | 15.4（12.2〜20.9）→ 12.5（10.4〜18.7） |
| 組版 | 1.0（0.8〜2.0）→ 1.1（0.9〜1.6） | 1.1（0.9〜1.9）→ 1.1（0.8〜1.4） |
| 入力から Canvas 更新まで | 22.1（19.9〜42.5）→ 24.2（18.8〜37.0） | 27.6（22.9〜34.3）→ 23.4（18.6〜30.9） |
| 入力から表示完了まで | 40.9（29.4〜53.7）→ 42.6（27.7〜55.9） | 40.3（30.9〜53.2）→ 42.8（33.5〜48.4） |

通常の比較は他のビルドと重なり、特に最後の組で両版とも時間が延びた。
追加の比較では両版を同じ六つの論理 CPU に限定した。専有はしていない。
引数準備と VM 実行はそれぞれ五組中四組で組内の中央値が短くなった。短縮幅は環境に依存する。
Canvas 更新の差は条件で逆転した。表示完了は Canvas 更新後二度目の
`requestAnimationFrame` までで、両比較で中央値が延びた。組ごとの方向は一定せず、
表示完了までの短縮は確認できない。目標の 30 ms 前後に未達。

ループの変更前の予備比較（三組）では引数準備と実行が 15.0（12.9〜18.0）→
11.5（10.1〜14.8）、表示完了が 37.1（29.1〜44.6）→ 38.3（29.4〜57.0）。
各変更単独の寄与は分離していない。ブラウザでの時間比較は計 3 起動で約 46 秒。
後述の一時的な計数も含めると計 7 起動で約 61 秒。ビルドと正しさだけの照合を除く。

## ネイティブでの原因調査

同じ見本と書体で、編集を加えず同じプロセスで二度実行した二度目の記録。
両版とも段落 37 件を再利用した。実行済みのスクリプト命令をディスパッチの単位で数えた。
初期化と終了時の解放を除き、各命令の前後で mimalloc への確保要求を一時的に集計した。
再確保では新しい容量を全量加算する。要求量の累計は常駐量や Wasm のメモリ使用量とは異なる。
キャッシュの衝突などにより確保回数は実行ごとに揺れる。

| 項目 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 命令数 | 167,997 | 147,980 |
| 命令中の確保要求 | 35,124 | 28,296 |
| 要求バイト数 | 10,905,621 | 2,871,206 |
| レジスタ数 | 62,286 | 62,319 |
| 終了時のスタック容量（要素数） | 124,572 | 62,335 |

変更前は最初の一時値のために 6,976,032 バイトを再要求した。変更後は最初の容量で足りた。
書体の数値 1,546 個は毎回読むが、変更後はその十進変換命令中の確保が 0 回になった。
リストの終端を記録するためプログラム内のレジスタは増える。数値列の長さに対して
変換回数は引き続き線形である。計数用の変更は比較用ビルドに含めていない。

## 再現

Linux x86-64、Core i7-12700、rustc 1.100.1、wasm-bindgen 0.2.130、Node.js 26.14.0、
Chromium 159.0.8154.58、940 × 780。両版とも release で Wizer を使った。
[ビルドの前提](../../web/playground/README.md)を参照。CPU 番号は測定機のもの。

```sh
export CHROMIUM="$(command -v chromium)"
s=web/playground/scripts
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
base=$(mktemp -d "$HOME/yumark-base.XXXXXXXX")
git worktree add --detach "$base/tree" 73f3059967
(cd "$base/tree" && npm ci --prefix web/playground &&
  CARGO_TARGET_DIR="$base/target" sh "$s/build-preview.sh" --precompile)
npm ci --prefix web/playground
sh "$s/build-preview.sh" --precompile
new="$t/yumark-preview.html"
old="$base/target/yumark-preview.html"
time timeout 100 node "$s/check-preview-start.mjs" "$new" "$old" --edit --both-prepared --five
time timeout 100 taskset -c 0,2,4,6,8,10 node "$s/check-preview-start.mjs" "$new" "$old" --edit --both-prepared --five
node "$s/check-preview-start.mjs" "$new" "$old" --both-prepared
node "$s/check-preview.mjs" "file://$new"
node "$s/check-preview-archive.mjs" "$new" "$t/yumark-preview.png"
node "$s/check-long-preview.mjs" "$new" "$old" --check
git worktree remove "$base/tree"
```

ネイティブで同じ原稿を実行する手順。上の一時的なカウンタは含まない。

```sh
dir="$t/yumark-preview"
symbols=$(sed -n 's/^const symbols = "\(.*\)";/\1/p' "$dir/worker.js")
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
printf 'build\nbuild\n' | "$t/debug/examples/math_pdf" --session --flow \
  examples/yumark_article/main.yu "$t/article.pdf" "$symbols" \
  "$dir/STIXTwoMath-Regular.otf" "$dir/HaranoAjiMincho-Regular.otf" \
  --body "$dir/HaranoAjiGothic-Medium.otf"
```

## 正しさ

- 見本と編集後の全ページ、原稿位置、モジュール変更と診断が公開版と一致した。
  数式内に和文を入れたときの一括実行との一致と、それを消したときの復元を追加で検査した。
  変換入力、古い応答、エラー復帰、倍率変更、下書きとファイルの往復も通過した。
- 97 ページ、原稿位置 138,268 件で差分実行と一括実行を照合した。スクロール、停止、
  原稿位置への移動、短い原稿への復帰を確認し、全ページが公開版と一致した。
- 十進変換の二つ目の出力だけが退避範囲に重なるテストは、短い `42` が直接変換されると
  キャッシュに当たらなくなった。同じ数値を先頭ゼロで 21 桁にした入力で従来の一回の
  ヒットを確認し、短い入力はヒットなしで同じ二つの元の値を復元することを別に検査した。

関連する Rust テストは 76 件、51 件、104 件の計 231 件が通過した。十進変換の境界例は
入力を追加した後にも単独で実行した。書式、依存グラフ、ワークスペースの検査も通過した。
全テスト、Lean の再検証、PDF のバイト比較は今回の対象に含めていない。

```sh
cargo test --locked -p yu-core --features syntax,pdf --test fold --test script_lists \
  --test yumark_chapters --test script_text -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_text -- decimal_width --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'recursive::branch::vm::' 'syntax::script::document::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_fair --test script_handler_state \
  --test script_handlers --test script_list_ports --test script_list_view --test script_queue \
  --test script_resumed_hygiene --test script_tail -- --test-threads=2
cargo fmt --all --check
cargo xtask check-graph
cargo check --locked --workspace
```
