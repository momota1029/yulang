# 二ページの原稿の編集から表示まで

2026-12-18。[計画](../plan/yumark.md)の二ページの見本を使い、事前コンパイル済みの
`dd8cf37476` と今回の版を比較した。VM と採番の変更は `86e1407874`、`851a08933b`、
`5849dd3c9b`、プレビューは `a50b246e6f`、計測器は `50a228be1e`。
[設計と核での扱い](../design/yumark-typesetting.md#二ページの編集時の退避と表示試作2026-12-18)を参照。

## 結果

「方法」の `1^2+` を `1^3+` に変え、元に戻し、もう一度変えた。
両版一回ずつの予熱後、順序を交替して五組、各版計15回の中央値と最小値〜最大値。単位は ms。
各組でブラウザのコンテキストを作り直す。同一組内の三回は連続した編集である。

| 区間 | 変更前 | 変更後 |
| --- | ---: | ---: |
| コンパイル | 3.9（3.3〜5.1） | 3.9（3.5〜4.8） |
| 引数の準備と VM 実行 | 24.3（20.9〜29.3） | 12.8（10.4〜16.6） |
| 組版 | 1.0（0.9〜1.5） | 1.0（0.8〜1.2） |
| 入力から Canvas 更新まで | 40.8（35.4〜47.6） | 22.1（19.3〜29.6） |
| 入力から表示完了まで | 58.0（42.2〜74.1） | 40.4（29.5〜53.8） |

表示完了までの中央値は 30.3% 短縮した。五組それぞれの三回の中央値もすべて短縮した。
従来の表示完了までを 30 ms 前後にする目標は未達。表示完了は従来どおり入力処理中から
Canvas 更新後二度目の `requestAnimationFrame` まで。追加した Canvas 更新の計測は
入力イベントを送る直前から対応する `view` までで、画面に現れる物理的な時刻は測っていない。
計測後に IME 用のハンドラを `addEventListener` で登録する修正を加えた。
比較は変換イベントを伴わない。単一 HTML は 21,820,682 → 21,795,167 バイト。

## 変更の根拠と範囲

- 予備の Wasm プロファイルで、継続の退避と連結リストの走査が目立った。
  変更前のネイティブ実行で初回書込みの記録から密な配列を作る箇所を一時的に数えると、
  29,807 スロットの退避が七回、30,030 スロットが五回。後者では記録が空だった。
  採番後の末尾再開、入れ子の範囲の退避、隣接する添字の読み方を変更した。
  計算結果の再利用で利用者の操作や出力を省略する変更はない。
- 二ページの原稿位置は1,468件。数式の変更では描画命令1件、原稿位置0件を送り、
  コメントだけを追加した場合は描画命令0件、原稿位置607件を送った。
  置換範囲の計算と字形の選別は表示範囲を線形に調べる。ページ全体が変わる場合は
  転送量を減らせないこともある。書体の組は固定し、表示倍率と原稿位置を変えて検査した。
- VM と採番を変えた予備比較は別のビルドと重なった。差分転送を加えた三組の比較では
  表示完了が 47.8 → 43.7 ms で変動が大きく、再描画の範囲と入力処理を見直して
  最終比較を五組にした。途中版ごとの効果は分離していない。
  Wasm の CPU プロファイル二回とブラウザ比較五回で計7起動、壁時計で約88秒。

## 再現

Linux x86-64、Core i7-12700、rustc 1.100.1、wasm-bindgen 0.2.130、Node.js 26.14.0、
Chromium 159.0.8154.58。両版とも release、Wizer で事前コンパイル。
同一ブラウザでネットワークを切り、940 × 780 で比較した。
[書体とビルドの前提](../../web/playground/README.md)を参照。

計測時の基準 `dd8cf37476` に対応する公開履歴は `0f974173f6`。
再現手順は `b168ed40d3` 上に同じ変更を載せ直した後者を使う。

```sh
export CHROMIUM="$(command -v chromium)"
s=web/playground/scripts
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
base=$(mktemp -d "$HOME/yumark-base.XXXXXXXX")
git worktree add --detach "$base/tree" 0f974173f6
(cd "$base/tree" && npm ci --prefix web/playground &&
  CARGO_TARGET_DIR="$base/target" sh "$s/build-preview.sh" --precompile)
npm ci --prefix web/playground
sh "$s/build-preview.sh" --precompile
new="$t/yumark-preview.html"
old="$base/target/yumark-preview.html"
time timeout 100 node "$s/check-preview-start.mjs" "$new" "$old" --edit --both-prepared --five
node "$s/check-preview-start.mjs" "$new" "$old" --both-prepared
node "$s/check-preview.mjs" "file://$new"
node "$s/check-preview-archive.mjs" "$new" "$t/yumark-preview.png"
node "$s/check-long-preview.mjs" "$new" "$old" --check
git worktree remove "$base/tree"
gio trash "$base"
```

## 正しさの確認

- オフラインで編集、リセット、節の追加、位置だけの変更、診断と復帰、古い応答、
  拡大、原稿への移動を検査した。字形変更の部分描画と全面描画の Canvas の画像を
  二つの倍率で照合した。複数行の置換と合成した日本語変換イベントで各一回の送信を確認した。
  下書きとファイルの往復、取消し、保存失敗も検査した。
- 97ページの検査では全ページの描画命令と原稿位置138,268件を差分実行、一括実行、
  変更前の版で照合した。スクロール、縮小、停止と復帰を含む。長い文書の速度は測っていない。
- Rust は以下の対象で単体50件、結合142件が通った。新しい採番の試験ではデバッグ用の
  既定スタックを超えたため、ネイティブの組版ツールと同じ32 MiBのスレッドで検査した。
  `cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` も通った。
- Lean は下記の対象をビルドし、関連する宣言の公理を検査した。追加した
  `parked_valid` は `propext` のみ、ほかは `propext` と `Quot.sound` に依存する。
  Rust の全テスト、Lean 全体のビルドと監査、実機の IME、他のブラウザは対象外。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'recursive::branch::vm::' 'syntax::script::document::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_fair --test script_handler_state --test script_handlers \
  --test script_list_ports --test script_list_view --test script_lists \
  --test script_queue --test script_resumed_hygiene --test script_tail \
  --test yumark_chapters -- --test-threads=2
cd lean
lake build --wfail Yulang.DeferredRegisters Fresh.ScriptList
{
  echo 'import Yulang.DeferredRegisters'
  echo 'import Fresh.ScriptList'
  grep '^#print axioms Yulang.DeferredRegisters' Audit.lean
  echo '#print axioms Fresh.ScriptList.Chunk.seek_exact'
} | lake env lean --trust=0 --stdin
```
