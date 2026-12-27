# 型の合流と循環検査にかかる費用（2026-12-27）

旧版 `43399e878a` と変更後 `73fc503e5d` を比較した。
[花とグラフ](../../../examples/yumark_graphics/main.yu)と[格子路](../../../examples/yumark_paths/main.yu)で、
`Graph::align_products` の実行命令数はそれぞれ 13.3%、13.8% 減った。
コンパイル本体の実行命令数の減少率は 1.7%、1.9% だった。

既定設定では、花とグラフの PDF 作成に要した時間の中央値が 27.8% 増えた。格子路では 4.1% 減ったが、
各組で比べると両原稿とも短縮は 6 組中 2 組だった。実時間の悪化が残る可能性がある。
この環境でシステム CPU 時間が大きく変動するため、追加でメモリのページサイズに関する設定を切り分けた。
設定による短縮分をコンパイラの変更によるものとは扱わない。
両版で Transparent Huge Pages（THP）を無効にして比べると、再コンパイルの中央値は旧版に比べて花とグラフで 8.0%、格子路で 4.0% 短縮した。

## 共通の形と一方向の要求

[型の順序](../../../spec/04-types.md)と[推論の核](../../../spec/10-inference-core.md)に従い、
構造を共有することと、値の下限や使い手の要求を持つことを区別する。
[検査の対象](../../design/2026-12-22-inference-cost.md)は未使用の宣言を含む。
別の推論や編集からの結果の持ち越しはない。

[分岐の合流](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/joins.rs)では、
合流点に入る辺を一時的に外し、残りの等式を解いた後で、同じ形を持つポートの集合を調べる。
等式を解けなかった場合は従来どおり元の診断処理に任せる。

- 構造がある集合では、少なくとも一つの元のポートが関数、積、リスト、名目型などの構造を持つ。
  逆に、構造を一つも持たない集合には、等式を解いても構造は生じない。
  したがって代表の形を一度調べれば、各ポートについて三つの表を検索する必要がない。
- 構造がない場合、どれかのポートに下限があることと、どれかのポートに上限があることを別々に集める。
  同じ走査で両方が分かる。下限だけを持つ別名が、他の分岐に対する要求を作ることはない。
  入ってくる辺のある代表から要求を逆向きに伝える。入れ子の項目の比較には辺に触れない代表の下限も残す。
- 共通の構成子の候補は同じ代表であれば同じ。構造がなく合流点として入力を受ける場合だけ、
  別名のどれかに下限があるかで「候補なし」と「混在」を区別する。候補を合わせる演算では同じ入力を何度加えても変わらない。
  そこで候補表はポート全体から、外した辺の端に現れる代表だけに絞った。元の辺を振り分ける際の順序は変えない。

ポート数を P、外した辺の数を J、その端に現れる代表数を A とする。
上限と下限の収集、要求の伝播、候補表の初期化は全体として引き続き O(P + J)。
候補表の領域は O(P) から O(A + 1) になり、二つの真偽値の表は引き続き O(P) を使う。
この評価に、項目どうしの比較や形の等式を解く費用は含めない。

## 循環の判定

[形の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)では
等式を解いて親を代表に圧縮した後、深さ優先で検査する。
経路上にある代表に戻る辺だけが循環を作る。検査済みの代表を複数の項目が共有しても問題ない。
同じ位置で複数の構造が競合している場合は引き続き失敗とする。
[等式の順序](../../../lean/Yulang/ShapeQueue.lean)や[積の統合](../../../lean/Yulang/ShapeProducts.lean)は変更していない。
これらの補題は今回の Rust の循環検査や合流処理を証明するものではない。

以前は各代表に入る辺を数え、構造間の辺があれば、入次数を減らすために子をもう一度列挙していた。
変更後は各代表の子を一度だけ列挙する。子への辺の総数を E とするとどちらも O(P + E)。
経路は再帰せずに保持し、幅の広いレコードの全項目をスタックに並べずにイテレータを保存する。
ポートごとの印と経路で O(P) の領域を使う。深い型ではイテレータを保持する分だけ経路の要素が大きくなる。
メモリ使用量のピークは未計測。

## 実行命令数

各版と各原稿の組で `math_pdf --timings --flow` を 1 回ずつ Callgrind で測定した。
Ir は呼び出し先を含む命令数。区間は重なるので足せない。
`Classes::close` は循環の判定以外にも、子の等式を解いたり代表までの経路を圧縮したりする。

| 原稿 | 区間 | 旧版 Ir | 変更後 Ir | 減少率 |
|---|---|---:|---:|---:|
| 花とグラフ | PDF 作成全体 | 1,530,260,115 | 1,507,844,718 | 1.5% |
| 花とグラフ | `Prelude::compile_body` | 1,234,753,146 | 1,213,171,178 | 1.7% |
| 花とグラフ | `Driver::solve_with` | 522,243,312 | 502,294,758 | 3.8% |
| 花とグラフ | `Graph::align_products` | 159,858,703 | 138,553,765 | 13.3% |
| 花とグラフ | `Classes::close` | 38,909,698 | 28,578,322 | 26.6% |
| 格子路 | PDF 作成全体 | 1,870,479,697 | 1,837,881,536 | 1.7% |
| 格子路 | `Prelude::compile_body` | 1,374,088,872 | 1,348,162,867 | 1.9% |
| 格子路 | `Driver::solve_with` | 555,946,424 | 531,990,241 | 4.3% |
| 格子路 | `Graph::align_products` | 183,038,530 | 157,710,797 | 13.8% |
| 格子路 | `Classes::close` | 44,965,095 | 32,852,219 | 26.9% |

## 実時間と CPU 時間

[全標本](measurements.jsonl)のうち、まず既定設定での 2 巡分（`group` 1、2）を示す。各巡で予熱 1 組と本測定 3 組を取り、組ごとに新旧の順序を反転した。
2 巡目は原稿と新旧の順を両方入れ替えた。各版が先に実行されるのは本測定の 6 組中 3 組ずつ。
各欄は予熱を除いた 6 回の中央値（最小–最大）。増減は変更後の中央値を旧版の中央値で割った値から 1 を引いたもの。
負なら短縮。最後の列は同じ巡、同じ `sample` で変更後の値が小さかった組の数。

### 各版のプロセスを維持して再コンパイル

[計測器](../2026-12-27-manuscript-compile/paired_compile.py)が
[各版の子プロセス](../2026-12-27-manuscript-compile/compile.rs)で標準環境と主原稿を維持する。
`compile_with_math_literals` を呼ぶ区間に依存先の処理は含む。主原稿の読み込み、標準環境の初期化、
スクリプトの実行、出力の照合は区間外。CPU 時間は子プロセス自身の `getrusage` で採った。
`child_cpu` は終了済みの子を対象とするため、ここでは 0 になる。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 実時間 | 228.711（185.730–286.772） | 258.746（219.334–289.230） | +13.1% | 1/6 |
| 花とグラフ | ユーザー CPU | 186.382（168.298–203.023） | 176.063（168.903–194.806） | -5.5% | 3/6 |
| 花とグラフ | システム CPU | 38.995（11.579–83.680） | 78.192（19.205–120.061） | +100.5% | 1/6 |
| 格子路 | 実時間 | 257.723（176.787–310.870） | 249.971（176.702–300.917） | -3.0% | 4/6 |
| 格子路 | ユーザー CPU | 186.565（169.196–259.503） | 182.414（176.681–208.918） | -2.2% | 3/6 |
| 格子路 | システム CPU | 61.367（4.170–96.489） | 46.421（0.000–115.719） | -24.4% | 3/6 |

### 毎回新しいプロセスで PDF を作成

[PDF の計測器](../2026-12-27-render/bench.py)で起動から書き出し、終了までを測った。
コンパイルは同じ呼び出しの中で `math_pdf` が報告した区間。CPU 時間はプロセス全体の値。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | コンパイル | 225.656（180.593–302.643） | 297.730（193.316–357.731） | +31.9% | 2/6 |
| 花とグラフ | 全体 | 269.430（216.027–377.013） | 344.416（229.122–394.879） | +27.8% | 2/6 |
| 花とグラフ | ユーザー CPU | 209.445（186.506–259.395） | 220.046（175.522–264.102） | +5.1% | 3/6 |
| 花とグラフ | システム CPU | 61.698（24.289–143.753） | 97.466（51.859–179.463） | +58.0% | 2/6 |
| 格子路 | コンパイル | 307.136（202.183–335.446） | 287.099（206.086–371.824） | -6.5% | 2/6 |
| 格子路 | 全体 | 363.729（253.442–408.720） | 348.880（260.585–441.547） | -4.1% | 2/6 |
| 格子路 | ユーザー CPU | 238.430（221.619–279.363） | 233.663（216.254–260.007） | -2.0% | 3/6 |
| 格子路 | システム CPU | 119.398（27.986–127.708） | 120.654（35.865–180.005） | +1.1% | 1/6 |

### Transparent Huge Pages（THP）の切り分け

最初の計測でシステム CPU 時間に大きな差が出た。Linux のこの環境では THP が `madvise`、
mimalloc は THP の利用を許可する設定だった。以下では子プロセスだけで
`MIMALLOC_ALLOW_THP=0` を指定して THP を無効にした。OS と製品の既定値は変えていない。

両版で THP を無効にして再コンパイルを 2 巡した（`group` 3、4）。時間帯が異なるため、
最初の 2 巡との単純な差は設定の効果を表さない。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 実時間 | 198.731（175.216–216.956） | 182.858（173.767–224.475） | -8.0% | 4/6 |
| 花とグラフ | ユーザー CPU | 188.599（171.231–212.799） | 174.877（169.597–212.379） | -7.3% | 4/6 |
| 花とグラフ | システム CPU | 7.984（0.000–11.899） | 8.023（0.194–12.043） | +0.5% | 3/6 |
| 格子路 | 実時間 | 219.371（190.770–232.267） | 210.643（185.747–243.138） | -4.0% | 5/6 |
| 格子路 | ユーザー CPU | 205.407（190.707–211.348） | 194.862（185.415–223.221） | -5.1% | 5/6 |
| 格子路 | システム CPU | 9.919（0.000–24.002） | 15.666（0.231–28.031） | +57.9% | 2/6 |

さらに [PDF の追加測定](pages.py)で、両版それぞれの既定と無効を交互に実行した（`group` 5）。
各条件 1 回ずつの予熱を除いた 3 回の中央値と範囲を示す。軽微なページフォールトは中央値のみ。
ディスクからのページ読み込みが必要となるメジャーページフォールトは本測定では 0 回だった。

| 原稿 | 版 | THP | 全体 ms | コンパイル ms | システム CPU ms | 軽微なページフォールト |
|---|---|---|---:|---:|---:|---:|
| 花とグラフ | 旧版 | 既定 | 234.760（228.250–239.006） | 198.251（194.115–200.901） | 48.235（39.969–55.666） | 12,046 |
| 花とグラフ | 旧版 | 無効 | 229.398（228.845–252.158） | 191.349（188.960–214.104） | 31.981（23.869–43.860） | 22,897 |
| 花とグラフ | 変更後 | 既定 | 253.253（239.304–262.218） | 213.396（205.193–218.300） | 53.268（52.771–68.165） | 12,004 |
| 花とグラフ | 変更後 | 無効 | 241.468（229.176–250.764） | 196.007（190.522–202.049） | 46.767（31.948–51.971） | 22,908 |
| 格子路 | 旧版 | 既定 | 299.920（296.822–308.722） | 243.010（238.387–246.221） | 77.903（60.469–87.756） | 15,841 |
| 格子路 | 旧版 | 無効 | 275.402（272.952–279.781） | 219.556（213.603–223.241） | 44.097（15.959–48.307） | 25,798 |
| 格子路 | 変更後 | 既定 | 311.292（297.624–316.612） | 239.046（229.798–259.287） | 87.920（84.449–96.710） | 15,837 |
| 格子路 | 変更後 | 無効 | 271.302（265.343–276.170） | 213.685（208.067–220.859） | 35.700（31.980–59.490） | 25,769 |

変更後のバイナリで設定だけを変えると、PDF 作成の実時間の中央値は花とグラフで約 4.7%、
格子路で約 12.8% 短縮した。軽微なページフォールトの回数は増えた。
旧版でもシステム CPU 時間の中央値が短くなった。両版の THP が無効でも花とグラフでは
旧版より変更後の PDF 作成時間が長い。今回の変動の原因を一つに特定できず、他環境への適用は未検証。

## 条件と予算

- Core i7-12700、WSL2、Linux 6.18.58.1 x86_64、Rust 1.100.1、release、mimalloc、
  Python 3.14.4、Valgrind 3.26.0。花とグラフは主原稿 3,240 バイト、1 ページ、格子路は 3,890 バイト、2 ページ。
- CPU 12 で Callgrind、CPU 8 で実時間を測定。共有環境のため各計時コマンドの前に、
  `/proc/stat` の 1 秒差分で CPU 8 と 9 がそれぞれ 15% 以下、全体が 5.2 コア相当未満の状態を 4 秒続けて待った。
  計時中の負荷は制御していない。
- 命令数の差が再コンパイルと PDF 作成にどう表れるかを調べるため、了承済みの拡張枠から
  最初に 65 起動を上限とし、PDF 作成で変更と THP の影響を分けるために 100 起動まで拡張した。
  計時上限は通して 600 秒。計測器を含め 100 起動（Callgrind 4、再コンパイル 8 × 3、PDF 4 × 9、
  追加の PDF 2 × 17、計測器が処理時間の形式を誤って解釈したことにより予熱中に中断した 2 起動）、
  合計 96.871 秒。ビルド、負荷待ち、別途行った出力の照合とテストは除く。

## 再現手順

この記録を追加したコミットのルートで、Linux、Bash、Rust、Python 3、Valgrind、TeX Live を使う。
論理 CPU の番号は環境に合わせて選ぶ。実測では旧版のビルド先からコンパイル済みの依存ライブラリを複製し、
`yu-core` は別々にビルドした。以下は空のディレクトリから始める手順。

```bash
set -eu -o pipefail
ulimit -s 65536
r=notes/verification/2026-12-27-align-products
v=notes/verification/2026-12-27-manuscript-compile
p=notes/verification/2026-12-27-render
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts" "$w/reversed"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
for version in before after; do
  rev=43399e878a
  jobs=2
  if [[ $version == after ]]; then rev=73fc503e5d; jobs=4; fi
  git worktree add --detach "$w/$version" "$rev"
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" \
    cargo build -j "$jobs" --locked --release -p yu-core --features syntax,pdf --example math_pdf)
  bin="$w/target-$version/release"
  dep=()
  for d in "$bin"/build/*/*/out; do dep+=(-L "dependency=$d"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$bin/build" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  rustc --cfg cpu --edition 2024 -C opt-level=3 "$v/compile.rs" "${dep[@]}" -o "$w/driver-$version"
  rustc --edition 2024 -C opt-level=2 "$r/inspect.rs" "${dep[@]}" -o "$w/inspect-$version"
  "$w/inspect-$version" > "$w/inspection-$version.txt"
  for task in graphics paths; do
    key="$w/$task-$version"
    src="examples/yumark_$task/main.yu"
    taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$key.cg" \
      "$bin/examples/math_pdf" --timings --flow "$src" "$key.pdf"
    callgrind_annotate --inclusive=yes --auto=no "$key.cg" > "$key.txt"
    "$bin/examples/math_pdf" --html "$src" "$key.html"
    echo "$version" | "$w/driver-$version" "$src" "$key.report" > /dev/null
  done
done
cmp "$w/inspection-before.txt" "$w/inspection-after.txt"
for task in graphics paths; do
  for ext in pdf html report; do cmp "$w/$task-before.$ext" "$w/$task-after.$ext"; done
done
for key in driver target; do
  ln -s "$w/$key-before" "$w/reversed/$key-after"
  ln -s "$w/$key-after" "$w/reversed/$key-before"
done
for dir in "$w" "$w/reversed"; do
  tasks="graphics paths"
  if [[ $dir == "$w/reversed" ]]; then tasks="paths graphics"; fi
  for task in $tasks; do taskset -c 8 python3 -B "$v/paired_compile.py" "$task" "$dir"; done
  for task in $tasks; do taskset -c 8 python3 -B "$p/bench.py" "$task" "$dir"; done
done
```

2 巡目は `before` と `after` が逆のバイナリを指す。保存時に `build` を元の版名へ戻し、巡を `group` に記録した。

追加計測では次のように実行した。4 巡目も同じように版名を戻した。

```bash
for dir in "$w" "$w/reversed"; do
  tasks="graphics paths"
  if [[ $dir == "$w/reversed" ]]; then tasks="paths graphics"; fi
  for task in $tasks; do
    MIMALLOC_ALLOW_THP=0 taskset -c 8 python3 -B "$v/paired_compile.py" "$task" "$dir"
  done
done
for task in graphics paths; do
  taskset -c 8 python3 -B "$r/pages.py" "$task" "$w"
done
```

## 検証

- [公開型と診断の照合](inspect.rs)では、フィールドの省略と既定値、`opt` と整数の合流、
  要素数の異なるタプルの 3 例で型と実行結果が一致した。存在しない項目の読み出しと、
  関数、タプル、タグ、レコードを渡した際の型エラーの合計 5 例で診断の原因と範囲が一致した。
- 花とグラフは PDF 41,714 バイト、HTML 39,132 バイト、格子路は PDF 86,958 バイト、
  HTML 135,161 バイト。ファイルごとに新旧で一致した。別途、制御命令数（83,322 と 96,242）、
  警告、数式の文字列、公開型、実行時の組版命令を含めた出力も両版で一致した。
  これらの原稿では警告、数式の文字列集合、公開型は空。描画の検査も通った。
- 合流を二段重ねて、別名から下限を加える場合と、下流から要求が伝わる場合を検査した。
  3 頂点の有向グラフ全 512 通りについて、積の循環判定を独立に求めた推移閉包と比較した。
  深さ 20,000 の関数型では各段の引数型と戻り値型を共有した。末端を先頭と同一視したときだけ循環を検出した。
- 先に対象を絞ってから範囲を広げた。単体テスト 169 件、`script_rows` の 303 件、他の統合テスト 20 組 583 件が通った。
  先に行った 17 件と 19 件はこの中に含む。既定で無効な計測 13 件は実行していない。
  ワークスペースと Wasm プレビューのビルド検査、整形、依存グラフの検査も通った。
  全テスト、実ブラウザ、Lean のビルドと公理監査、他の OS や CPU での比較は行っていない。

```bash
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  script::rows::graph::joins:: only_the_arrow_result_equation_reveals_the_enum_at_the_join \
  script::rows::shape:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- script::rows:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- \
  joins:: joined_ products:: product_defaults:: fields:: presence:: spreads:: defaults:: \
  structured:: annotations:: inherited:: lists:: equality_impl:: recursive_tags:: manuscript:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_shape_diagnostics --test script_partial_annotations --test script_patterns --test script_pairs --test script_ranked_fields --test script_reference_annotations \
  --test script_stored_arrows --test script_apply --test script_lists \
  --test script_list_ports --test script_list_view --test script_poly \
  --test script_weak --test script_casts --test script_choice --test script_handlers --test script_families \
  --test script_modules --test yumark_chapters --test typeset --no-fail-fast -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --target wasm32-unknown-unknown --locked -p yu-core --features syntax,pdf --example yumark_preview
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
```
