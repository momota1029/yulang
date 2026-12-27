# Yumark の字形計測、曲線描画と動画出力（2026-12-27）

和文ラベル 512 個の計測速度は **8.76 倍**、コンパイル済みの曲線と円弧の実行速度は **1.55 倍**になった。
2 秒の動画の描画と圧縮は、動く曲線で 18.1%、静止区間で 23.3% 短縮した。
この 4 項目は各 3 組とも短縮した。**PDF 作成全体では改善を確認できなかった。**

旧版 `18ad6fe7e8` と最終版 `02ded5a3dc` を比較した。動画の描画と圧縮は Python 部分が確定した
中間版 `8f920519df` で測り、完成品は最終版でも照合した。
表は予熱後 3 組の中央値と範囲（最小–最大）。短縮率が負の行では時間が延びた。
[全試行の記録](measurements.jsonl)は、`group` が `1` なら旧版と中間版、`2` と `3` は旧版と最終版、
`watch` は中間版と最終版を比較したもの。

| 処理 | 変更前 (ms) | 変更後 (ms) | 中央値の短縮率 |
| --- | ---: | ---: | ---: |
| 和文ラベル 512 個の計測 | 11.196（10.665–14.173） | 1.279（1.187–1.298） | 88.6% |
| リサージュ曲線と円弧の実行 | 29.357（28.375–36.105） | 18.889（18.382–19.333） | 35.7% |
| 動く曲線の描画と圧縮 | 339.332（319.833–361.289） | 277.876（249.267–290.842） | 18.1% |
| 静止区間の描画と圧縮 | 266.633（255.811–270.369） | 204.426（156.601–246.742） | 23.3% |
| 花とグラフの原稿実行 | 34.107（18.223–35.925） | 22.150（18.188–28.914） | 35.1% |
| 花とグラフのコンパイル | 243.382（236.214–268.097） | 305.441（224.689–357.028） | −25.5% |
| 花とグラフの PDF 全体 | 327.758（274.746–335.748） | 368.239（298.277–409.015） | −12.4% |
| 格子路のコンパイル | 265.954（235.977–515.529） | 285.933（277.959–325.303） | −7.5% |
| 格子路の PDF 全体 | 324.334（288.223–588.366） | 350.089（346.984–390.816） | −7.9% |

### PDF の再計測

花とグラフは原稿実行が全組で短縮した一方、初回の比較で PDF 全体は全組で遅くなった。
格子路もコンパイルに 236–516 ms と大きな振れがあった。そこで同じコマンドで
子プロセスのユーザー CPU 時間とシステム CPU 時間も分けて記録した。

| 処理 | 変更前 (ms) | 変更後 (ms) | 中央値の短縮率 |
| --- | ---: | ---: | ---: |
| 花とグラフの PDF 全体 | 366.417（362.247–442.500） | 345.708（328.045–489.084） | 5.7% |
| 花とグラフのコンパイル | 275.361（260.641–336.889） | 298.729（276.635–427.242） | −8.5% |
| 花とグラフの原稿実行 | 52.515（32.261–55.703） | 17.921（16.788–19.288） | 65.9% |
| 花とグラフのユーザー CPU 時間 | 211.768（208.938–228.265） | 225.851（219.608–231.985） | −6.7% |
| 花とグラフのシステム CPU 時間 | 147.838（136.159–233.046） | 111.992（99.058–267.522） | 24.2% |
| 格子路の PDF 全体 | 367.350（342.560–393.928） | 412.513（366.423–451.535） | −12.3% |
| 格子路のコンパイル | 287.558（268.793–317.027） | 326.800（294.008–359.628） | −13.6% |
| 格子路の原稿実行 | 33.274（31.121–38.638） | 42.770（29.925–44.727） | −28.5% |
| 格子路のユーザー CPU 時間 | 242.514（240.711–267.523） | 244.346（242.492–263.620） | −0.8% |
| 格子路のシステム CPU 時間 | 123.244（100.296–123.779） | 164.233（121.247–183.735） | −33.3% |

花とグラフの PDF 全体は最初の比較と短縮率の符号が逆になった。追加の比較でも
原稿実行は全組で短縮したが、ユーザー CPU 時間の中央値は延びた。
格子路の PDF 全体は 2 回の比較でともに中央値が延び、追加の比較では
システム CPU 時間の差が約 41 ms あった。遅くなる可能性は残る。原因を今回の変更だけに特定できない。

## 処理の内訳と予備比較

花とグラフを各版 1 回、Valgrind 3.26.0 の Callgrind で測った。
`valgrind --tool=callgrind --callgrind-out-file=graphics.cg "$bin/examples/math_pdf" --timings --flow examples/yumark_graphics/main.yu graphics.pdf`
の後、`callgrind_annotate --inclusive=yes --auto=no graphics.cg` で関数の呼出し先を含む命令数（Ir）を読んだ。

| 対象 | 旧版 | 中間版 | 最終版 |
| --- | ---: | ---: | ---: |
| プロセス全体 | 1,698,823,979 | 1,638,743,988 | 1,621,517,180 |
| `Prelude::compile_body` | 1,320,295,368 | 1,328,210,311 | 1,327,768,340 |
| `Program::run_session` | 224,951,603 | 161,168,570 | 144,473,835 |

原稿実行の命令数は旧版から 35.8% 減った。中間版からの減少は 10.4%。
最終版でも全体の 81.9% をコンパイルが占める。命令数の割合と経過時間の割合は区別する。

動画の予備比較では、旧版の同じ入力で `subprocess.Popen` の `pipesize=1048576` と
`-vf` の直前の `-filter_threads 1` の有無を調べた。既定、容量変更、フィルター変更、両方の順と
その逆順を交互に実行した。既定のパイプ容量は 65,536 バイト。
予熱各 1 回を除く 3 回で描画から圧縮完了までの中央値と範囲はそれぞれ
425.553（417.615–425.655）、332.350（311.638–365.623）、
430.193（427.628–461.280）、328.303（305.743–337.716）ms。
全 16 回とも同じ 132,490 バイトだった。容量変更だけで全組が短縮し、スレッド設定は維持した。

### 中間版との比較と動画の CPU 時間

| 処理 | 変更前 (ms) | 変更後 (ms) | 中央値の短縮率 |
| --- | ---: | ---: | ---: |
| 旧版 → 中間版、和文ラベル | 10.926（10.650–11.164） | 1.205（1.151–1.218） | 89.0% |
| 旧版 → 中間版、曲線と円弧 | 26.283（24.850–26.496） | 17.064（17.044–17.386） | 35.1% |
| 中間版 → 最終版、曲線と円弧 | 18.871（18.740–18.900） | 18.821（17.987–20.357） | 0.3% |
| 旧版 → 中間版、花とグラフの原稿実行 | 22.504（22.254–26.544） | 81.743（20.498–106.038） | −263.2% |
| 旧版 → 中間版、花とグラフの PDF 全体 | 389.684（377.360–452.635） | 444.057（358.954–610.481） | −14.0% |
| 旧版 → 中間版、格子路の PDF 全体 | 339.023（251.617–466.252） | 259.973（254.316–509.605） | 23.3% |
| 動く曲線の描画側 CPU 時間 | 189.314（178.311–201.708） | 178.624（152.185–187.452） | 5.6% |
| 動く曲線の FFmpeg CPU 時間 | 467.727（444.952–505.314） | 478.626（433.076–519.772） | −2.3% |
| 静止区間の描画側 CPU 時間 | 110.516（108.066–115.533） | 3.375（3.116–3.792） | 96.9% |
| 静止区間の FFmpeg CPU 時間 | 490.114（471.748–569.058） | 347.046（266.195–371.630） | 29.2% |

中間版と最終版の曲線と円弧の実行時間は範囲が重なる。レジスタの表を替えたことで
花とグラフの実行命令数は減ったが、この曲線単独で追加の時間短縮は確認できなかった。

## 実装の範囲

- [数式の文字列と図中のラベル](../../../crates/yu-core/src/typeset/pdf/shape.rs)を
  同じ書体で続けて計測するとき、フォントの解析結果、文字体系ごとの配置手順、字形ごとの輪郭の外接矩形を再利用する。
  本文用の既存の手順表と同じく上限は 8 個で、適用できない文字列は通常の処理に戻す。
  外接矩形のキーは 16 ビットの字形番号で、書体ごとに登場した字形だけを記録する。
  文字列をまたいで字形列や位置を流用せず、合字、結合文字、上下の移動量をその都度反映する。
  [図の組み立て](../../../crates/yu-core/examples/math_pdf/scene.rs)では一つの原稿内だけ、
  [数式の計測](../../../crates/yu-core/examples/math_pdf/texts.rs)では一書体の計測中だけ保持する。
  単発の `FormulaText::measure` も残した。
- [曲線](../../../lib/std/mark/drawing.yu)では、正弦の多項式の 9 段を同じ順に展開し、
  角度ごとのリストとループを省いた。円弧の接線の係数を弧ごとに一度だけ求め、点が一つの描画命令は
  座標の文字列を直接つなぐ。標本数に比例する計算と、出力に比例する領域は引き続き必要になる。
- [継続の退避](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals.rs)では、
  レジスタの初回書込みを記録する表に、VM のほかの整数添字の表と同じ `FxHashMap` を使う。
  キーは内部で割り当てたレジスタ番号に限る。各番号の最初の値だけを残し、復元先は重ならない。
  [DeferredRegisters.replay](../../../lean/Yulang/DeferredRegisters.lean) が扱う相異なるキーの列の
  列挙順には依存しない。表の大きさは書き換えたレジスタの種類数に比例する。
  Lean の核、言語仕様、書込みを記録する条件に変更はない。Rust 実装や描画結果の形式証明は行っていない。
- [動画](../../../tools/yumark_movie/render.py)の静止区間は、不透明な紙面で 2 フレーム以上、
  標準のカメラと話者処理、話者表示と字幕マスクがともになく、映像の指示が空または固定の `cover` の場合に限る。
  最初の 1 枚を描き、色変換の後で FFmpeg の `tpad` により指定のフレーム数まで複製する。
  60 枚なら生画素の転送量は 221,184,000 から 3,686,400 バイトに減る。圧縮は全フレームに対して行う。
  動きのある区間では毎回描画する。Linux で複数枚を送る場合に限りパイプの容量を 1 MiB に広げ、
  権限が足りなければ既定値を使う。区間のキャッシュキーには従来から `render.py` の内容が入る。

## 入力と計測方法

機材は Core i7-12700、WSL2 x86_64、Linux 6.18.58.1、Rust 1.100.1、release ビルド。
Python 3.14.4、Pillow 12.1.1、cairocffi 1.7.1、Cairo 1.18.4、FFmpeg 8.0.1 を使用した。
論理 CPU 8 で原稿と処理別の比較を行い、動画では 8–11 を使った。
各組は新旧を一度ずつ実行する。予熱 1 組の後に 3 組を測り、各組の先頭を新旧交互にした。
予熱を含めて毎回、出力を最初の旧版とバイト単位で照合した。
記録の `sample=0` が予熱で、時間の単位は ns。

- [処理別の比較](bench.py)では [Rust の小プログラム](run.rs)を版ごとに起動したまま、
  [2,048 区間のリサージュ曲線と 280 度の円弧](polyline.yu)をコンパイル済みの状態から実行した。
  2,049 点の計算と描画命令の出力を含む。別に「半径 0 / 角度 0 度」から番号を 511 まで変えた
  512 個のラベルを原ノ味明朝で計測した。新版の書体ごとの初期化は毎試行の計時内に含む。
  描画命令と各ラベルの幅、上下の寸法、字形番号、文字の範囲、送り、位置の照合用書出しは計時外。
  `child_cpu` は子プロセス終了時に集計されるので、常駐するこの比較では使わない。
- PDF は [前回の比較プログラム](../2026-12-26-yumark-render/compare.py)の `document` を使用した。
  [花とグラフ](../../../examples/yumark_graphics/main.yu)は 144 区間の花 3 個とグラフ 1 本を載せた 1 ページ、
  [格子路の論文](../../../examples/yumark_paths/main.yu)は 2 ページ。毎回プロセスを起動してファイルに出力した。
- [曲線の動画](../2026-12-26-yumark-render/curves.yu)は 1280 × 720、30 fps、60 フレーム、無音。
  同じ絵コンテと時刻表を読み、新旧とも `opaque=True` を指定した。
  動く例では 361 点の線を 2 本なぞる。静止例ではその線をなぞる指示だけを取り除いた。
  描画から H.264 圧縮完了までを測り、原稿のコンパイル、紙面の画像化、音声、区間のキャッシュ、最終結合は含めない。
  描画と圧縮は同時に進むため、CPU 時間を加算して実経過時間とはしない。

### 計測量

今回の計測枠は 112 プロセス、計時対象の合計 600 秒。
PDF 54、処理別 9、動画 20、パイプとスレッドの予備比較 18、Callgrind 3、
権限不足で実行できなかった `perf record` 1 の計 105 プロセス、合計 83.531 秒。
比較用の各親プロセス、動画ごとに 1 回の `pdftoppm` も数えた。
このほかに `perf` の利用可否の確認 1 回がある。ビルド、正しさだけの照合、計測前の負荷待ちは計時外。
各比較を開始する前に、論理 CPU 8 と 9 の使用率が各 15% 以下で、
マシン全体の使用が 5.2 コア未満の状態が 4 秒続くのを待った。専有環境ではない。

## 出力と回帰の確認

- [角度の照合](angles.yu)は −720 度から 720 度までの整数と境界付近を含む小数 8 点について、
  正弦・余弦・極座標を文字列にした。正負の円弧 12 本も含む 332,497 バイトが一致した。
  半径 0、掃く角度 0 度と 361 度の診断も一致した。
- [曲線の検査](../../../tools/census/yumark_graphics.py)で小数座標、変換、選択可能なラベル、
  編集後のグラフとエラー回復を確認した。花とグラフ、格子路の PDF と HTML はそれぞれ新旧一致。
  比較プログラムで使った 3 書体とは別に、STIX Two Math 指定でも格子路の論文を出力し、
  数式の位置と 7 本のリンク先を確認した。
- [論文の検査](../../../tools/census/yumark_paths.py)では関数を個別に呼んだ。`uneven_rows` は通ったが、
  [前回](../2026-12-26-yumark-render/README.md)と同じ 2 件が新旧ともに失敗した。
  `display_spacing` の間隔は 16.140 bp（期待 20.955 bp）、
  `block_spacing` の英文例は 2 ページ（期待 3）。
  該当する `spacing.pdf` 12,128 バイト、`blocks.pdf` 29,745 バイトはそれぞれ新旧一致。期待値は変更していない。
- `yulang movie` に別々の空のキャッシュを与え、絵コンテ、時刻表、字幕、無音の WAV、
  完成した MP4（135,167 バイト）、`ffmpeg -map 0:v -f framemd5` の 60 枚の出力を照合した。
  いずれも一致した。別に不透明な背景に円を描いた静止区間を、拡大あり・なし、
  各 1、2、3、30、61 フレームで比較した。10 組とも MP4 は一致し、`ffprobe` で 30 fps と指定の枚数を確認した。
- Rust は字形・レジスタ 18 件、描画・書体 11 件、統合テスト 9 組 275 件、Python は動画関連 91 件が通った。
  整形、依存グラフ、ワークスペース、Wasm プレビュー、既定機能なしのビルド検査も通った。
  テスト全体、実ブラウザ、他の OS と FFmpeg の版、Lean のビルドと公理監査は未実行。

## 再現手順

この記録を追加した版のルートで実行する。動画用の Python と FFmpeg、Poppler、
TeX Live の `kpsewhich` と下記フォントが必要。シェルは Bash。CPU 番号は環境に合わせる。
中間版は `8f920519df`、最終版は `02ded5a3dc`。動画の Python 部分は両版で同じである。

```bash
set -eu -o pipefail
r=notes/verification/2026-12-27-render
v=notes/verification/2026-12-26-yumark-render
w=$(mktemp -d)
export YUMARK_FONTS="$w/fonts" YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export YUMARK_MOVIE_PYTHON="$(command -v python3)"
mkdir "$w/fonts" "$w/intermediate"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
ulimit -s 65536
for name in before after; do
  revision=18ad6fe7e8
  if [[ $name == after ]]; then revision=02ded5a3dc; fi
  git worktree add --detach "$w/$name" "$revision"
  (cd "$w/$name" && CARGO_TARGET_DIR="$w/target-$name" CARGO_BUILD_JOBS=2 \
    cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf --bin yulang)
  bin="$w/target-$name/release"
  mkdir "$w/$name-movie"
  taskset -c 8-11 "$bin/yulang" movie "$v/curves.yu" --cache "$w/$name-movie/cache" \
    -o "$w/$name-movie/curves.mp4"
  "$bin/yulang" run "$r/angles.yu" > "$w/angles.$name"
  dir="$bin/build"
  lib=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)
  dep=()
  for d in "$dir"/*/*/out; do dep+=(-L "dependency=$d"); done
  if [[ $name == after ]]; then dep+=(--cfg reuse); fi
  rustc --edition 2024 -C opt-level=3 "$r/run.rs" "${dep[@]}" \
    --extern yu_core="$lib" -o "$w/driver-$name"
done
cmp "$w/angles.before" "$w/angles.after"
cmp "$w/before-movie/curves.mp4" "$w/after-movie/curves.mp4"
taskset -c 8 python3 -B "$r/bench.py" stages "$w"
for task in graphics paths; do
  taskset -c 8 python3 -B "$v/compare.py" "$task" "$w/target-before/release" "$w/target-after/release"
done
# CPU 時間をユーザーとシステムに分けて記録した追加の比較
for task in graphics paths; do
  taskset -c 8 python3 -B "$r/bench.py" "$task" "$w"
done
for task in video still; do
  taskset -c 8-11 python3 -B "$r/bench.py" "$task" "$w"
done
```

中間版の比較では上の `after` のリビジョンを `8f920519df` に替える。
レジスタの変更だけを比較する場合は中間版と最終版の `driver-after` をそれぞれ
`$w/intermediate/driver-before` と `$w/intermediate/driver-after` に保存し、
`taskset -c 8 python3 -B "$r/bench.py" stages "$w/intermediate"` を実行する。

## 検証コマンド

```bash
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --target wasm32-unknown-unknown --locked -p yu-core --features syntax,pdf --example yumark_preview
cargo check --locked -p yu-core --no-default-features
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  recursive::branch::vm::handlers::locals:: typeset::pdf::shape:: typeset::pdf::mixed::cache:: \
  --include-ignored --test-threads=2
mkdir "$w/fullfonts"
cp -P "$w/fonts/"* "$w/fullfonts/"
for f in $(sed -n '/const ROMAN:/,/const IPA:/p' crates/yu-core/examples/math_pdf/texts.rs | grep -oE 'lm[a-zA-Z0-9-]+[.]otf'); do
  ln -s "$(kpsewhich "$f")" "$w/fullfonts/$f"
done
ln -s /usr/share/fonts/truetype/liberation/LiberationSans-*.ttf "$w/fullfonts/"
YUMARK_FONTS="$w/fullfonts" cargo test --locked -p yu-core --features syntax,pdf --example math_pdf -- \
  panels::drawing:: texts:: --include-ignored --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test typeset --test cli_pdf \
  --test yumark_chapters --test script_apply --test script_lists --test script_choice \
  --test script_handler_state --test script_handlers --test script_resumed_hygiene \
  --no-fail-fast -- --include-ignored --test-threads=2
(cd tools/yumark_movie && python3 -B -m unittest discover -v)
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
```
