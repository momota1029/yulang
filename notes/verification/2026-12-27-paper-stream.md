# 整数入力を持つ紙面を一つの HTML 応答で動かす

[原稿内の入力](2026-12-26-paper-inputs.md)で、操作時に追加のファイルを取得せず、HTML の受信中にも一部の操作を完了できるようにした。今回の対象は `std::mark::inputs` を使う `paper` の既定出力である。[候補を別に置く指定](2026-12-27-paper-lazy-data.md)と外付け JS は引き続き選べる。自由入力の `--input` と `web` はこの配布形式を使わない。

## どの結果をいつ渡すか

初期値の本文、図、数式は HTML に組んでおく。[math_pdf](../../crates/yu-core/examples/math_pdf/html/inputs.rs) は本文の `\example` の値を検査したときに、入力の宣言順にそろえて渡す。[発行処理](../../apps/yumark-app/src/publish/paper/bounded/embedded.rs) は、組版済みの候補から必要なものを既存の分岐表で選ぶ。原稿を再評価する処理は加えていない。

1. 各入力を初期値から 1 目盛り動かした場合、左右の端に動かした場合、本文中の例を選んだ場合の結果を、分岐表とともに先に置く。親の値を下げるときは、子孫の上限も宣言順に直してから候補を選ぶ。
2. 連打で到達しやすい 2〜4 目盛りの結果を続け、残りを最後に置く。同じ結果を複数の設定が選ぶときは、最も早い組に一度だけ収める。
3. 分岐表の参照先は初期要素を再利用する `null`、組版済みの文字列、後続のデータを指す `[組番号, 添字]` のいずれか。後続の組には gzip 圧縮して Base64 にした文字列の配列を入れる。外付け版と `--lazy-data` では従来の分岐表と文字列をそのまま使う。

候補の HTML が合計 128 KiB 未満、本文の例が 64 件を超える場合、先に置く分を除いた残りが 64 KiB 未満のいずれかなら、候補を一つにまとめる。中間の組を独立させるのは、その組が 16 KiB 以上、最後の組が 64 KiB 以上のときだけである。これらの境界は発行時に分割の手間を抑えるための目安で、入力や表示内容は変えない。

入力数を `a`、例の数を `e`、変更可能な箇所の数を `s`、分岐表の最大の深さを `h` とする。分割を試すときに新しく調べる設定は最大 `10a + e` 組で、各組で `s` 箇所の表を深さ `h` までたどる。入力の全直積は作らない。優先順の記憶量は候補数に比例し、文字列は借用して圧縮用の JSON に書き出す。組を分けると圧縮辞書を共有できない分、転送量は増えうる。

## 読み取りと表示

[読み手](../../apps/yumark-app/web/paper/embedded.js) は、後続のデータ用 `script` に次の要素ができるか、文書の解析が終わるまで、その内容を読まない。HTTP 応答の途中では、要素があっても文字列が途中で途切れている場合がある。分岐表を含む最初の組の圧縮前 JSON が 512 KiB 以下なら、空き時間に展開する。残りも合わせて 512 KiB 以下なら、文書の解析後にそれらも空き時間に展開する。先に操作された場合と同じ結果を共有する。

[表示処理](../../apps/yumark-app/web/paper/bounded.js) は、入力が変わるたびに前回の読み取り先を使って関係する部分を探す。必要な結果がそろい、最後の指定に対応し、各断片が元の要素と同じ種類と番号を持つときにまとめて切り替える。受信が途中で終わって後続の組を展開できない場合、入力欄を直前の値に戻し、届いた分は使えるままにする。

[核の `Paper.Bounded.partial_exact`](../../lean/Yulang/ScreenPublication.lean) は、選んだ各結果について、利用可能なら正しい分岐表の選択結果が得られると仮定する。合法な入力で、指定が最新かつ全箇所の結果が利用可能なら評価結果に一致し、それ以外では直前の表示を保つ。Rust による優先順の決定、バイト列の復号、ブラウザの挙動はこの命題の範囲外である。

## 配布物と挙動

`paper --strip-source` から得た各 HTML と `gzip -n9c` で圧縮した本文のバイト数を示す。候補数は、再利用する初期値を除き、図や式の各部分に保存された文字列を数えた。

| 原稿 | HTML | gzip | 最初 | 中間 | 最後 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [球面と立方体の影](../../apps/yumark-app/web/paper/projection.yu) | 197,600 | 92,226 | 22 | 14 | 22 |
| [タイル](../../apps/yumark-app/web/paper/rectangle.yu) | 45,594 | 17,371 | 125 | — | — |
| [ログの区間集計](../../examples/config-file-text/latency/interval.yu) | 78,258 | 31,341 | 20 | — | 303 |

射影について、今回の同梱版で `--strip-source` に加えるオプションごとに、同じ方法で圧縮したバイト数を示す。キャッシュを使わずに初期値で開く場合の値である。下で時間を比較した前回の配布物とは、操作用 JS とページのヘッダーが異なる。

| 追加指定 | HTML | 最初に取得する JS | 初回変更時の JS | 合計 |
| --- | ---: | ---: | ---: | ---: |
| なし | 92,226 | 0 | 0 | 92,226 |
| `--external-js` | 22,097 | 64,471 | 0 | 86,568 |
| `--lazy-data` | 24,845 | 0 | 61,688 | 86,533 |
| `--external-js --lazy-data` | 22,142 | 2,581 | 61,688 | 86,411 |

3 記事の分岐表と候補を復元し、従来の配布物の JSON と照合した。参照の重複と未参照の文字列はなかった。Chromium、Firefox、WebKitGTK で射影 135 組、タイル 72 組、ログ 5,050 区間を検査した。Chromium で従来の公開版と 3 記事を比較し、幅 390 と 960 の明色、幅 420 の暗色で JavaScript の有無を変えた 18 画面が一致した。幅 390 から印刷した PDF も計 8 ページの描画結果（144 dpi）と抽出テキストが一致した。

[受信を止めるテスト](../../apps/yumark-app/web/check/embedded.rs) は、二つの後続の組について、それぞれ 16 文字を送った時点で応答を保留する。初めの保留中に端への移動と例の選択ができ、次の保留中に `d=13` も使える。最後まで待つ指定とその取消し、未完のコピー、受信後のオフライン操作も検査する。CSS の `scripting` メディア特性が使える場合は、操作欄の場所を先に確保する。スクリプトの配信に失敗したり、実行をポリシーで禁止されたりすると空白が残る場合がある。

次の点もローカルで調べた。

- Firefox と WebKitGTK では同一オリジンの検査用ページ内から射影を開き、gzip の出力を同じ 2 か所でフラッシュして保留した。[保留中の入力と表示の検査](../../apps/yumark-app/web/check/embedded.js)が通り、検査用ページと射影以外の HTTP 要求はなかった。
- Chromium で初期値以外の URL から 3 記事を開き、初期値に戻し、再度同じ値を指定した。通常時、`requestIdleCallback` と `Uint8Array.fromBase64` が使えない場合、空き時間のコールバックが実行されない場合の計 9 通りで、各記事の HTTP 要求は HTML 1 回だけだった。
- Chromium で射影の次元と項数を `(10,4)`、`(11,5)`、`(13,6)`、`(15,8)`、`(2,2)`、`(10,4)` と変え、画面幅 390 と 960 で変化する 2 式の右辺をマウス操作で選択した。24 回とも `getSelection().toString()` が表示中の右辺の選択用文字列と一致した。OS のクリップボードは読んでいない。

## 最初の描画と操作

射影で操作欄が使えるようになったら、右矢印で `(d,k)=(10,4)` から `(11,4)` に変えた。比較対象は前回の `--external-js --lazy-data` の配布物と、今回の単体 HTML。どちらにも同じ記事名、`noindex`、データ URL のアイコンを付けた。単体 HTML はこの加工を含めて 197,666 バイトになった。計測中は両方の図のラベルと式、入力値がそろっていることも調べた。

単位は ms。予備測定を 1 組行い、続く 3 組は順序を交互に変えた。各欄は中央値 [最小, 最大]。別々の中央値は足し合わせていない。

| 測定箇所 | 前回の追加取得版 | 今回の単体 HTML |
| --- | ---: | ---: |
| ページを開いてから最初の描画（FCP） | 196 [180, 204] | 196 [184, 204] |
| 数式を含む段落の文字 | 196 [180, 204] | 204 [196, 208] |
| 操作欄のラベル | 404 [376, 432] | 376 [372, 388] |
| 最初の入力から表示値の変更 | 430.9 [426.2, 443.3] | 2.0 [1.7, 2.7] |
| 最初の入力から画面更新の目安 | 461.6 [447.4, 465.9] | 27.0 [27.0, 29.2] |
| ページを開いてから上記の画面更新の目安 | 934.5 [895.4, 946.5] | 444.5 [442.3, 452.4] |

前回は初期 HTML が 22,141 バイト、操作用 JS が 2,493 バイト。初めて値を変えるときに 61,688 バイトの JS を追加で取得し、その通信に 413.7 [411.2, 422.4] ms かかった。今回は HTML だけで 92,244 バイト。初回の操作に追加の取得はなく、3 回とも HTML の受信完了（569.5 [567.4, 571.0] ms）より前に表示を切り替えた。操作しない場合にも最後まで読むと 67,610 バイト多く受信し、操作した場合でも合計で 5,922 バイト多い。転送量はすべて `gzip -n9c` で圧縮した本文で、HTTP ヘッダーを含めていない。

右矢印を 3 回続けて押す試験では、単体 HTML のうち中間の組を最後の組とまとめた試作版と、分けた今回の版を比較した。最初の入力から `d=13` の画面更新までの目安は 146.0 [109.0, 177.5] ms と 91.9 [88.5, 94.9] ms。前者では 3 回とも受信後、後者では 3 回とも受信中に更新した。ただし、まだ届いていない候補が必要な場合はその部分の受信を待つ。サーバーや中継が応答を保留する場合にも、受信中に操作できる時間は短くなる。

### 条件と限界

2026 年 12 月 27 日、日本時間。Linux x86-64（WSL2）、Core i7-12700、Rust 1.100.1。ローカルの Rust 製計測プログラム（dev ビルド）が、各リクエストで 100 ms 待ってから圧縮済みの本文を 1.6 Mbps 相当で約 4 ms 分ずつ送った。複数の応答は帯域を共有する。Chromium 159.0.8154.58 headless、390 × 844、倍率 1、GPU と HTTP キャッシュを無効化、CPU 減速なし。各比較で新しいプロファイルを使い、同じブラウザで交互に開いた。ほかのビルドと計算機を共有した。

段落と操作欄の文字は Element Timing で測定した。数式 SVG の各字形の表示時刻は測っていない。操作欄の有効化後に 2 フレーム、スクロールとフォーカス後に 2 フレーム待ち、ブラウザにキー入力を送った。`input` イベントから `output` の値の更新を観測し、更新後の 2 回目の `requestAnimationFrame` までを画面更新の目安とした。物理画面への提示時刻や INP、実機、公開サーバー、DNS や TLS の所要時間は未測定。最初の描画の小さな差については結論を出せない。

計測一式 `yumark-timings.zip` の `reading` と `progress` に上記の値を記録した。両方とも同梱した入力とプログラムで再現できる。単体 HTML の旧版との比較、受信後の操作、端への移動、連続入力の試作を含め、計測プログラムの起動は計 8 回、合計 73.04 秒。`summarize` は保存済みの 8 組の記録を読み、計測を再実行せずに表と CSV を作る。

```sh
export CARGO_TARGET_DIR="$PWD/target"
cargo build --locked --manifest-path replay/Cargo.toml --bins
target/debug/summarize
unset EARLY RAPID DISTANT
EARLY=1 target/debug/paper-paint pair fixtures/lazy fixtures/ready 100 1600 > reading.ndjson
EARLY=1 RAPID=1 target/debug/paper-paint pair fixtures/edges fixtures/ready 100 1600 > progress.ndjson
```

## ビルドと回帰検査

リポジトリ直下で `YUMARK_FONTS` と `CHROMIUM` を指定し、ビルド先を別にした。`math_pdf` の入力関連 7 件、発行処理 16 件と CLI 6 件が通った。整形、依存関係、ワークスペースの型検査も通った。`math_pdf` の `spec`、`Dimensions`、`dimensions` と `tex_symbols::letter` に未使用の警告が出た。

```sh
export RUST_MIN_STACK=33554432
cargo build --locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yulang --example math_pdf --bin yumark-app
cargo test --locked -j1 -p yu-core --features syntax,pdf --example math_pdf \
    -- html::inputs:: --test-threads=1
cargo test --locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yumark-app --test publish -- --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

`cargo yumark-web` と `cargo yumark-paper` で作った Wasm をそれぞれ `YUMARK_WEB_RUNTIME` と `YUMARK_PAPER_RUNTIME` に指定した。自由入力などを含む配布用コマンドのブラウザ検査 18 件が通った。上記の 3 記事の HTML に Wasm は含まれない。

```sh
cargo build --release --locked -j1 -p yu-core -p yulang-lsp -p yulang-dap -p yumark-app \
    --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp --bin yulang-dap \
    --bin yumark-app --example math_pdf
cargo test --release --locked -j1 -p yu-core -p yulang-lsp -p yumark-app \
    --features yu-core/syntax,yu-core/pdf --test yumark_web -- --ignored --test-threads=1
```

[配布用スクリプト](../../scripts/package-release.sh)の `--fonts` 付きで Linux x86-64 用のアーカイブを作成した。展開先を `$app` として `scripts/release/web-smoke.sh "$app/bin/yulang" "$app/share/yulang/examples"` が通った。開発ツールが見えない `PATH` でも、同梱版からログの集計と 3 記事の HTML、PDF を生成できた。HTML は開発用ビルドと一致し、PDF は各 1 ページだった。原稿と入口 4 枚の控えから 2 サイトのテスト用ファイルを再生成し、各 5 ファイルを照合した。公開サーバーには書き込んでいない。

同梱版で 3 原稿から上の 4 形式を生成した。`--lazy-data` の候補ファイルはどれも前回と一致し、`--external-js` と併用する場合の操作用 JS は 3 原稿共通だった。3 ブラウザでローカルファイルを検査し、再試行を含めて全 36 通りで各原稿の全設定が通った。Firefox で 4 形式を連続して開いた最初の検査では、タイルの `--external-js` で `output` が取得できなかった。単独では通り、追跡用の検査では次のページで検査用接続が時間切れになった。接続の制限時間を延ばし、開いた URL、`readyState`、入力に対応する `output` の個数を確認してから同じ検査を行うと、4 形式とも通った。最初の失敗の原因は特定できなかった。

### 核の検査

`lean/` で `lake build --wfail Yulang.ScreenPublication` を実行した。`lake build --wfail` は最初に設定した時間制限に達したため、完了分を再利用して再開し、2,730 ジョブのビルドが通った。`lake env lean --trust=0 Audit.lean` の公理監査は Yulang の 150,153 宣言、SpecExamples の 41 宣言で通った。`Yulang.ScreenPublication.Paper.Bounded.partial_exact` の公理依存は `propext`、`Classical.choice`、`Quot.sound`。続いて [Lean CI](../../.github/workflows/lean.yml) の `lake env lean --trust=0 --run` の実行例 24 本が通った。
