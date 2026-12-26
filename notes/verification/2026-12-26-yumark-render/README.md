# Yumark の行組み、曲線描画と動画出力（2026-12-26）

[格子路の論文](../../../examples/yumark_paths/main.yu) 2 ページと
[花、グラフ、図式](../../../examples/yumark_graphics/main.yu) 1 ページを PDF にした。
動画は [リサージュ曲線](curves.yu) を 2 色でなぞる無音の 2 秒間。全試行で同じ入力から同じバイト列が得られた。

表は予熱を除く 3 回の中央値と範囲（最小–最大）。短縮率が負の行では時間が延びた。
[全試行の記録](measurements.jsonl)の時間は ns 単位。

| 処理 | 変更前 (ms) | 変更後 (ms) | 中央値の短縮率 |
| --- | ---: | ---: | ---: |
| 格子路の論文のコンパイル | 1509.630（1495.127–1690.968） | 1691.300（1545.343–2169.424） | −12.0% |
| 格子路の論文の行組み | 6.240（5.985–12.256） | 4.434（3.682–6.317） | 28.9% |
| 格子路の論文の PDF 全体 | 1885.244（1831.600–1985.216） | 2091.029（1791.291–2581.318） | −10.9% |
| 花とグラフのコンパイル | 1294.143（1204.110–1698.638） | 1229.351（1198.186–1383.663） | 5.0% |
| 花とグラフの原稿実行 | 83.942（72.366–136.747） | 68.261（58.792–80.415） | 18.7% |
| 花とグラフの行組み | 2.206（2.126–2.551） | 1.291（1.272–1.550） | 41.5% |
| 花とグラフの PDF 全体 | 1633.395（1472.826–1914.663） | 1554.607（1528.354–1574.829） | 4.8% |
| 動画の描画側の CPU 時間 | 409.450（384.544–411.095） | 316.876（316.764–345.212） | 22.6% |
| FFmpeg の CPU 時間 | 1288.320（1238.048–1347.068） | 1228.980（1168.504–1405.332） | 4.6% |
| 動画の描画から圧縮完了まで | 1109.975（1055.760–1340.773） | 933.260（933.168–1009.828） | 15.9% |

- 格子路の行組みは 3 組中 2 組で短縮した。PDF 全体は 2 組で遅くなり、
  コンパイルだけでも中央値が 1,510 ms から 1,691 ms に延びた。
  変更した字形処理はコンパイル後に走る。この試行では PDF 全体の改善を確認できない。
- 花とグラフの原稿実行は 3 組とも短縮した。花 3 個とグラフを各 144 区間で描く。
  PDF 全体の時間は新旧の範囲が重なり、差をはっきり区別できない。
- 動画は 3 組とも描画側の CPU 時間と圧縮完了までの実経過時間が短縮した。
  描画と FFmpeg は並行して動くため、各 CPU 時間は足し合わせていない。
  FFmpeg の圧縮設定は変更していない。

## 変更の範囲

- [組版](../../../crates/yu-core/src/typeset/pdf/shape.rs)では、文字列全体が既存のキャッシュにないときに、
  OpenType の字形選択と配置の手順を同じ書体の同じ文字体系で再利用する。
  ひとつの `Shaper` が保持する手順は最大 8 個。左から右に組み、言語指定と追加機能のない本文に限る。
  文字体系が未決定のときや上限を超えた新しい文字体系では従来の `rustybuzz::shape` を使う。
  テキストの切り方と合字の範囲は変わらない。単独のラベルと数式内の計測も従来どおり。
- [曲線の標本点](../../../lib/std/mark/plot.yu)と[円弧の区間](../../../lib/std/mark/drawing.yu)では、
  候補を一つずつ選び直す `nondet::list` と `each` の組を、区間の `map` に置き換えた。
  前者は両端を含む n + 1 個、後者は n 個の値を昇順の添字で得る。
  `samples` は終端で `hi` を直接渡し、座標の計算順も保つ。有限の入力に対する純粋な列の対応は
  [OrderedLoops.answers_eq](../../../lean/Yulang/OrderedLoops.lean) で全件を残す場合に当たる。
- [動画](../../../tools/yumark_movie/render.py)では、固定カメラで紙面を拡大する `cover` の背景を
  線や字幕を重ねる前に保存する。複数フレームの区間に限り、1280 × 720 × 4 バイト（約 3.52 MiB）を追加で使う。
  同じ変換行列のときだけ画素を戻し、線やマーカーは毎フレーム描く。
  背景の拡大は区間の最初の 1 回に減り、毎フレームの画素数に比例する転送は残る。
  拡大しない場合、ズーム・揺れ・脈動のある場合や不透明と確定できない画像は従来どおり描画する。
  この保存は一区間内だけで、[区間をまたぐ再利用の規則](../../design/2026-12-26-yumark-movie.md#区間ごとに再利用できるもの)は変えない。

言語仕様と核の変更はない。Rust、Python と核の等価性は未証明。Lean の実行と公理監査は行っていない。

## 測り方

Core i7-12700、Linux x86-64、rustc 1.100.1 の release、Python 3.14.4、
cairocffi 1.7.1、Cairo 1.18.4、Pillow 12.1.1、NumPy 2.3.5、Poppler 26.01.0、FFmpeg 8.0.1。
ほかのビルドやテストと計算機を共有した。CPU の割り当ては固定したが専有していない。
比較基準は `ce10540a58` で、変更後はそこに本記録の直前の 3 コミットの差分だけを適用した。
並行開発分が入った公開時点の全体を測り直してはいない。

[比較用スクリプト](compare.py)が各入力で新旧を 1 回ずつ予熱し、順を交替しながら 3 組測った。
PDF は毎回新しいプロセスで `math_pdf --timings --flow` を実行した。
`lines` は本文の行組み、`execute` は原稿実行、`wall` は起動からプロセス終了まで。
動画は同じ紙面と時刻表から `encode` で 1280 × 720、30 fps、H.264、3 スレッドの一区間を作った。
`render_cpu` は親プロセス、`child_cpu` は子プロセス、`wall` は関数呼び出しの実経過時間。
原稿のコンパイル、紙面の画像化、音声と字幕の合成はこの動画の計時に含めない。
PDF は論理 CPU 8、動画は 8–11 を使った。

別実行ファイルと FFmpeg をそれぞれ同じ条件で比較するため、利用者の了承を得た拡張枠を使用した。
予備比較 5、比較用スクリプト 3、計時対象の子プロセス 24 の計 32 起動。
計時用コマンド合計は約 42 秒（秒単位で集計）。ビルド、素材の準備と照合専用の実行は枠外。

## 個別の処理での予備比較

実装を選ぶために、同じマシンのビルド中にも個別の処理を測った。以下はその観測で、上の時間には足せない。

- 格子路の親原稿から ASCII 以外の 1,005 文字（203 種）を取り出した。
  原ノ味明朝で一文字ずつ新旧の `Shaper::append` に渡し、字形番号、位置、幅、バイト範囲を照合した。
  CPU 時間は 1.637（1.609–1.646）ms と 0.386（0.349–0.540）ms。
- 放物線を 2,048 区間で描き、円弧を加えるスクリプトで `samples` の新旧の定義を比較した。
  [売上集計と同じ計時方法](../register-throughput/groups/mixed/resident.rs)で入力原稿を引数から読み込むようにして、
  コンパイル後の実行だけを測った。
  73,828 バイトの描画命令が一致した。実経過時間は 43.740（34.875–62.141）ms と 19.969（19.642–23.483）ms。
- [前回の売上集計](../register-throughput/groups/mixed/plain.md)について、数量と売上の加算を一周にまとめる試作も調べた。
  同じ 6 万行、1,000 店舗で 2 列への加算と出力配列の初期化を Rust で比較した。
  CPU 時間は 0.266（0.243–0.303）ms と 0.211（0.196–0.256）ms。
  差は 0.055 ms で、実際の VM では式の照合が加わる。今回の変更には含めなかった。

いずれも論理 CPU 8 で、予熱 1 周の後、順を交替した。字形は 1 周 8 回の平均を 3 周、
描画命令は 1 周 1 回を 3 周、集計は 1 周 24 回の平均を 5 周測った。

放物線の照合に使った原稿を下に示す。予備比較では `std::mark::plot` の読み込みを外し、
新旧それぞれの `samples` を `my` で定義して同じ実行器で比較した。
標準ライブラリに組み込んだ後にも両方の CLI で下記を実行し、出力を照合した。

```yu
use std::mark::drawing::*
use std::mark::plot::*

my wave(x:float) = pt(x, x*x)
my points = samples 2048 0 100 wave
my picture = drawing 120000 120000:
    draw: polyline points
    draw: arc(pt(8000,8000), 4000, -20, 280)
say picture.contents
```

## 出力の照合と回帰検査

- 格子路と花の PDF は各 86,958、41,714 バイト、HTML は各 134,696、38,944 バイトで新旧一致。
  [作図の検査](../../../tools/census/yumark_graphics.py)が通った。逆向きの区間では
  コールバックが 900、500、100 の順に一度ずつ目盛りを描くことと、折れ線がその 3 点を通ることを検査した。
  −360 度の円弧が 4 本の 3 次曲線になることも検査した。
  別途、区間数 1、2、3、7、32、127 で増加、減少、両端が同じ場合の計 18 列と、
  開始角 5 種、正負 2 方向、掃引角 8 種（0.1、90、90.01、180、180.01、270、270.01、360 度）の
  円弧 80 本を照合した。描画命令 140,537 バイトが一致し、各列の両端・点の順番と各円弧の分割数を検査した。
- 動画の一区間は 132,490 バイト。別途、空のキャッシュから新旧の CLI でそれぞれ出力し、どちらも再利用は 0/1。
  2 本の完成 MP4（135,167 バイト）、全 60 フレームの復号結果（FFmpeg の `framemd5`）、
  紙面 PDF、時刻表、字幕、無音の WAV が一致した。
- 明朝とゴシックの字形処理とキャッシュの単体テスト 3 件、Rust の対象 5 スイート 135 件、
  動画の Python テスト 41 件が通った。フォントや FFmpeg が必要で通常は無効のテストも含む。
- [論文の検査](../../../tools/census/yumark_paths.py)は新旧とも失敗した。
  `display_spacing` の AMS 形式で本文と数式の間隔が 16.140 bp（期待 20.955 bp）。
  後続を個別に実行すると `block_spacing` の英文見本が 2 ページ（期待 3）。
  該当する PDF はそれぞれ 12,128、29,692 バイトで新旧一致。期待値は変更していない。
  格子路の論文自体は STIX Two Math 指定でも一致し、数式の位置と 7 リンクの参照先の検査が通った。

## 主比較の再現

この記録を追加したコミットのルートで実行する。
[動画の実行環境](../../../examples/yumark_movie/README.md)の Python パッケージ、Cairo、Poppler、FFmpeg、
TeX Live の `kpsewhich` と下記 3 書体を使う。音声合成は不要。
論理 CPU の番号は環境に合わせて選ぶ。

```bash
set -eu -o pipefail
r=notes/verification/2026-12-26-yumark-render
w=$(mktemp -d)
record=$(git log -1 --format=%H --diff-filter=A -- "$r/measurements.jsonl")
git worktree add --detach "$w/before" ce10540a58
git worktree add --detach "$w/after" ce10540a58
git diff "$record~4" "$record^" | git -C "$w/after" apply
for name in before after; do
  (cd "$w/$name" && CARGO_TARGET_DIR="$w/target-$name" CARGO_BUILD_JOBS=2 \
    cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf --bin yulang)
done
before="$w/target-before/release"
after="$w/target-after/release"
export YUMARK_FONTS="$w/fonts" YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export YUMARK_MOVIE_PYTHON="${YUMARK_MOVIE_PYTHON:-$(command -v python3)}"
mkdir "$YUMARK_FONTS"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$YUMARK_FONTS/$f"
done
for task in paths graphics; do
  taskset -c 8 "$YUMARK_MOVIE_PYTHON" -B "$r/compare.py" "$task" "$before" "$after"
done
"$after/yulang" movie "$r/curves.yu" --cache "$w/cache" -o "$w/curves.mp4"
taskset -c 8-11 "$YUMARK_MOVIE_PYTHON" -B "$r/compare.py" video \
  "$w/before/tools/yumark_movie/render.py" "$w/curves.movie"
```

## 検証コマンド

同じ差分を `c577496abd` に適用して字形関連の単体テストを、
`ec75e1c9b2` に適用して統合テストを実行した。公開前に整形、依存グラフ、
ワークスペース、Wasm の検査を再実行した。テスト全体の実行と実ブラウザでの動作は未確認。

```bash
CARGO_BUILD_JOBS=1 cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  typeset::pdf::shape:: typeset::pdf::mixed::cache:: --include-ignored --test-threads=1
CARGO_BUILD_JOBS=1 cargo test --locked -p yu-core --features syntax,pdf \
  --test typeset --test cli_pdf --test yumark_chapters --test script_apply --test script_lists \
  --no-fail-fast -- --include-ignored --test-threads=1
(cd tools/yumark_movie && "$YUMARK_MOVIE_PYTHON" -B -m unittest discover -v)
python3 -B tools/census/yumark_graphics.py "$after/examples/math_pdf"
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --target wasm32-unknown-unknown --locked -p yu-core --features syntax,pdf --example yumark_preview
```

上記とは別に `python3 -B tools/census/yumark_paths.py "$after/examples/math_pdf" "$w/paths"`
および変更前の実行で、先に述べた間隔の検査が失敗した。
