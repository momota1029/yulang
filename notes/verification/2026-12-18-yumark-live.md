# 長い原稿の Wasm プレビューと下書き保存

2026-12-18。[計画](../plan/yumark.md)に沿ったローカル試作。
計測した実装は `182832aabb`。比較の基準は [二ページ版](2026-12-18-yumark-wasm-preview.md)の `d65ea42dbe`。
[設計](../design/yumark-typesetting.md#wasm-で編集と組版を行う試作2026-12-18)も参照。

## 開く、保存する、戻す

Rust の wasm32-unknown-unknown ターゲット、wasm-bindgen 0.2.130、Node.js、
TeX Live の kpsewhich、STIX Two Math、原ノ味明朝 Regular と原ノ味角ゴシック Medium を使う。
リポジトリのルートで次を実行する。

```sh
sh web/playground/scripts/build-preview.sh
t=$(realpath "${CARGO_TARGET_DIR:-target}")
```

`$t/yumark-preview.html` を Chromium で直接開く。外部への通信や PDF への書き出しは不要。
左下の「保存」または Ctrl / ⌘ + S で `manuscript.yumark.json` をダウンロードし、
「開く」で読み直す。形式は `format` が `yumark`、`version` が 1、`active` が選択中の
ファイル名、`files` がファイル名から本文への対応。対象は `main.yu`、`introduction.yu`、
`method.yu`、`conclusion.yu`、`experiment.yu` の五つ。改行はエディタと同じ LF に揃える。
読み込み中に別の編集や読み込みがあれば、古い読み込みを破棄する。

下書きは編集が 300 ms 途切れたとき、タブが非表示になったとき、ページを離れるときに
ブラウザの localStorage に保存する。同じ場所のページを再度開くと直近の下書きが復元される。
保存先はブラウザとページの場所に依存する。複数タブでは最後の保存が優先される。
ブラウザの設定や空き容量で保存できなければ、左下に警告を出す。
大切な原稿は「保存」でファイルにも残す。履歴や任意のディレクトリの同期は扱わない。

## 速度を比べる手順

Linux x86-64、Core i7-12700、rustc 1.100.1、Chromium 159.0.8154.58。
[検査スクリプト](../../web/playground/scripts/check-long-preview.mjs)に二つの HTML を渡す。
基準版は別の worktree とビルド先で用意する。計測はオフラインで行う。

計測時の基準 `d65ea42dbe` に対応する公開履歴は `4cb3cbb994`。
再現手順は `b168ed40d3` 上に同じ変更を載せ直した後者を使う。

```sh
npm ci --prefix web/playground
export CHROMIUM="$(command -v chromium)"
base=$(mktemp -d "$HOME/yumark-base.XXXXXXXX")
git worktree add --detach "$base/tree" 4cb3cbb994
(cd "$base/tree" && CARGO_TARGET_DIR="$base/target" sh web/playground/scripts/build-preview.sh)
time timeout 190 node web/playground/scripts/check-long-preview.mjs \
  "$t/yumark-preview.html" "$base/target/yumark-preview.html"
git worktree remove "$base/tree"
gio trash "$base"
```

ブラウザ一つの中で毎回新しいコンテキストを使う。画面は 940 × 780。
最初に同梱の二ページを開き、序論の末尾に二改行と和文 38 文字の 6 回繰り返しを 600 組加える。
序論は 412,185 バイト、全体で 97 ページになる。次に「方法」の `1^2+` を `1^3+` に変える。
各版を一度ずつ予熱し、新旧の先後を交替して三組を測る。初回はナビゲーション開始から、
編集は入力イベント中から Canvas 更新後の二回目の requestAnimationFrame まで。
実行欄は引数の準備と VM の実行を含む。組版欄は実行出力の解釈から全ページの配置と
原稿位置の取得まで。範囲の JSON 化、転送、描画、フレーム待ちは表示時間に含まれる。

単位は ms。中央値と括弧内に最小値〜最大値を記す。

| 対象 | 基準版 | 今回 |
| --- | ---: | ---: |
| 二ページでの初回表示 | 2035.4（1745.7〜2316.2） | 1808.6（1595.6〜2628.9） |
| 97 ページに伸ばした直後の表示 | 4492.8（3718.0〜4531.4） | 1610.9（1441.5〜2405.0） |
| 数式の一文字変更から表示まで | 1017.4（814.7〜1051.0） | 139.5（137.4〜147.8） |
| 同じ変更のコンパイル | 13.6（13.1〜18.8） | 10.9（10.8〜13.0） |
| 同じ変更の実行 | 104.2（94.5〜120.7） | 75.6（71.7〜78.5） |
| 同じ変更の組版 | 28.6（25.9〜32.3） | 20.2（18.7〜23.5） |

- 数式の変更では両版ともコードと 637 段落を再利用した。表示までの中央値は 86.3%、
  実行は 27.4% 短縮した。先頭表示時の転送は 97 ページから 2 ページ、
  原稿位置は 138,268 件から 2,596 件になった。全体の改ページと参照解決は毎回行う。
  同じ文を繰り返すので書式と文字列がよく一致する。別の原稿や機種で同じ短縮率は保証しない。
- HTML は 30,208,232 → 17,504,153 バイト、Wasm は 10,597,219 → 8,496,660 バイト。
  wasm-bindgen で名前セクションを除き、単一 HTML 中の大きな資産を gzip 圧縮した。
  展開にはブラウザの DecompressionStream が必要。三書体の内容は変えていない。
  初回表示時間は三組中二組で新版が遅く、中央値の差から高速化したとは判定できない。
- 計測は計 5 起動、壁時計で約 145 秒。最初の長い入力を Playwright の fill で与えた回は待機が
  時間切れになり、以後は textarea の値を設定して input を発火した。再試行と Node の
  CPU プロファイルで全ページの文字列化と VM の負荷を調べた。一次比較では表示までの中央値が
  935.2 → 183.1 ms、実行が 99.2 → 102.7 ms で、実行の差は不明瞭だった。
  短いリストの再利用と連続読取りを加え、同じ手順で上表を採った。各変更単独の寄与は分離していない。

## 再利用の境界

- 文字列の表は 256 件、全引数で 4096 バイト以内。区切りが含まれなければ書記素を走査せず
  不一致と分かる。分割は実際の結果が 513 個以内の場合に保持する。
- 文書のリストの表は既存の 512 件。新たに 2〜8 要素の列を作る場合と、入れ子のリストから
  行を取り出す場合に、全要素が真偽値、符号付き 64 ビット整数、64 バイト以内の文字列なら
  表を使う。ハッシュは候補を選ぶだけであり、衝突しても列全体の一致を要する。
  取り出した範囲だけをコピーする。書込み、型変換、継続の退避、要求と出力は都度実行する。
- 長さ 32 以上の連結木を添字で読むとき、同じ根の直前の添字が記録されていれば
  既存のループ用カーソルを使う。以後も根と次の添字が一致すれば木の根からの探索を省ける。
  カーソルは書込み先ごとに木の高さまでの弱参照を持つ。実行の終了時に捨てる。
  飛び飛びのアクセスには従来の 256 件の探索表を使う。
- Lean の `ScriptBatches.node_exact` が扱うキーに列全体を加えた。
  新規構築がキーの列を返すという前提で、表の参照結果と更新後の表の正しさを扱う。
  Rust のメモリ所有、カーソル、実際の命令列、ブラウザでの版の選択は照合試験の範囲である。

## 正しさの検査

```sh
cargo fmt --all --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'typeset::' 'syntax::script::document::' 'recursive::branch::vm::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test yumark_chapters \
  --test typeset --test pagination --test script_lists --test script_list_ports \
  --test script_list_view --test script_text --example math_pdf -- --test-threads=2
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
bin="$t/release/examples/math_pdf"
python3 -B tools/census/yumark_article_chapters.py "$bin"
(cd "$t/yumark-preview" && "$bin" --map --flow main.yu ../paper.pdf \
  '𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C' \
  STIXTwoMath-Regular.otf HaranoAjiMincho-Regular.otf --body HaranoAjiGothic-Medium.otf > ../paper.map)
YUMARK_MAP="$t/paper.map" node web/playground/scripts/check-preview.mjs "file://$t/yumark-preview.html"
node web/playground/scripts/check-long-preview.mjs "$t/yumark-preview.html"
node web/playground/scripts/check-preview-archive.mjs "$t/yumark-preview.html" "$t/yumark-preview.png"
(cd lean && lake build --wfail Yulang.ScriptBatches &&
  { echo 'import Yulang.ScriptBatches'; grep -E '^#print axioms Yulang\.(PrimitiveMemo|ScriptBatches)' Audit.lean; } > "$t/CheckBatches.lean" &&
  lake env lean --trust=0 "$t/CheckBatches.lean")
```

- 整形、依存グラフ、ワークスペース検査、対象の Rust テスト 57 + 158 件に成功した。
  長い段落を使って再開を二度実行する場合の出力順序、失敗、復帰、引数変更を比較した。
  新設した行抽出試験の初稿では、添字式を直接 `say` した結果に根の表示と同じ引用符を仮定した。
  最終版は出力と根の両方を表あり・なしで比較し、引用符付きの期待値は根に対して検査する。
- `PrimitiveMemo` と `ScriptBatches` の六定理について `#print axioms` で公理依存なし。
  Lean 全体のビルドと全宣言の監査、Rust 全テストは今回の検査に含めていない。
- 二ページの原稿位置 1,468 件をネイティブ版と照合。数式の変更と節の挿入について
  一括と差分の描画命令と原稿位置が一致した。同じブラウザ検査をループバックでも実施した。
  再現時は `python3 -m http.server 18765 --bind 127.0.0.1 --directory "$t/yumark-preview"`
  を別端末で起動し、`node web/playground/scripts/check-preview.mjs http://127.0.0.1:18765/`
  を実行してからサーバーを停止する。
- 長い版は新規コンパイルと差分の両方で全ページを順に表示した。
  各ページの描画命令と対応表の JSON を SHA-256 で照合し、全 97 ページと位置 138,268 件が一致した。
  表示中の Canvas はこの画面で最大 5 枚以内。古い成功の後にエラーとなった場合の末尾への移動、
  復帰後の中央ページでの拡大とクリック、二ページへの短縮、停止後の再起動も検査した。
- 保存検査ではオフラインのまま日本語と未定義名を含む二つの章を編集し、実際のダウンロード、
  ファイル選択、再読み込み、破損・部分欠落・未知の版の拒否、置き換えの取り消しを試した。
  ブラウザの保存容量不足を模擬してもファイルに書き出せた。
  Chromium 以外、複数タブでの同時編集、実際の IME 入力中の遅延、PDF と Canvas の画素比較は未検証。
