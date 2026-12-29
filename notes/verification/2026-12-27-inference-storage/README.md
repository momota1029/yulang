# 型推論の候補を複製するときの作業領域（2026-12-27）

旧版 `9ec96917da` と変更後 `3742407e82` を比較した。
[花とグラフ](../../../examples/yumark_graphics/main.yu)（3,240 バイト）と
[格子路](../../../examples/yumark_paths/main.yu)（3,890 バイト）に同じ標準ライブラリを使った。

コンパイル 1 回で Rust が要求した累計サイズは、花とグラフで 21,188,391 バイト（7.83%）、
格子路で 23,765,767 バイト（7.41%）減った。空の配列を 1 本から 2 本に増やした分は、
それぞれ 5,898,849 バイト、6,808,458 バイトの減少だった。要求回数の減少率は 0.13% と 0.12% で、
効果は大きな配列の確保に集中した。両原稿で生存量の最大増分と終了時の増分は変わらなかった。

既定設定で再コンパイルの中央値は花とグラフで 0.6% 増え、格子路で 19.1% 減った。
PDF 作成全体では 8.4% と 12.5% 短縮したが、両版で mimalloc の Transparent Huge Pages（THP）の利用を無効にすると 5.9% と 4.4% 増えた。
システム CPU 時間の変動と、条件によって増減が反転することから、安定した時間短縮は確認できていない。
両原稿で累計要求量が下がり、生存量のピークが増えなかったので、2 本まで保管する実装を採用した。

## コンパイル一回の割り当て

[集計用プログラム](count.rs)は Rust のグローバルアロケータへの要求を mimalloc に渡す。
原稿と標準の Prelude を読み込んだ後、`compile_with_math_literals` の呼び出し中だけを集計した。
中間版 `2c56cd7ecb` は空の配列を種類ごとに 1 本、最終版は 2 本まで保持する。
増減率は旧版と最終版の比較。原稿と版の組ごとに新しいプロセスで 1 回ずつ測定した。下表はその実測値であり、細かい差には実行ごとの揺れがあり得る。

| 原稿 | 項目 | 旧版 | 中間版 | 最終版 | 増減 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 新規（回） | 1,361,009 | 1,360,148 | 1,359,522 | -0.11% |
| 花とグラフ | 再確保（回） | 54,896 | 54,600 | 54,526 | -0.67% |
| 花とグラフ | 合計（回） | 1,415,905 | 1,414,748 | 1,414,048 | -0.13% |
| 花とグラフ | 累計要求量（B） | 270,587,391 | 255,297,849 | 249,399,000 | -7.83% |
| 花とグラフ | 生存量の最大増分（B） | 51,453,064 | 51,453,064 | 51,453,064 | 0.00% |
| 花とグラフ | 終了時の増分（B） | 29,223,600 | 29,223,600 | 29,223,600 | 0.00% |
| 格子路 | 新規（回） | 1,508,226 | 1,507,261 | 1,506,711 | -0.10% |
| 格子路 | 再確保（回） | 59,279 | 58,971 | 58,887 | -0.66% |
| 格子路 | 合計（回） | 1,567,505 | 1,566,232 | 1,565,598 | -0.12% |
| 格子路 | 累計要求量（B） | 320,569,018 | 303,611,709 | 296,803,251 | -7.41% |
| 格子路 | 生存量の最大増分（B） | 64,946,266 | 64,946,266 | 64,946,266 | 0.00% |
| 格子路 | 終了時の増分（B） | 38,316,991 | 38,316,991 | 38,316,991 | 0.00% |

新規にはゼロ初期化を含め、成功した要求だけを数えた。累計要求量には再確保のたびに新しいサイズ全体を加える。
生存量は解放で元のサイズを引き、再確保では新旧の差だけを加える。最大増分と終了時の増分は呼び出し直前が基準。
終了時にはコンパイル結果と数式の文字列集合をまだ保持している。
これらは Rust が要求したサイズであり、アロケータの内部領域、物理メモリ使用量（RSS）、実際にコピーされた量は測っていない。

## 再利用の範囲

[推論の作業領域](../../design/2026-12-22-inference-cost.md#別の成分に移るときの作業領域)の境界を維持する。
[型の順序](../../../spec/04-types.md)と[推論の核](../../../spec/10-inference-core.md)が扱うのは
型と制約であり、Rust の配列の確保容量は [DispatchTransport](../../../lean/Yulang/DispatchTransport.lean) などに渡すグラフに含まれない。

- 宣言群を処理する `solve_with` の中で、[値と効果行のポート列](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/ports.rs)に空の配列を各 2 本まで保管できるようにした。
  最初のスナップショットで保管場所を作る。同時に生きているグラフはそれぞれ自分の配列を持ち、複製時には元の要素を順に写す。
  保管場所が空なら通常どおり新しく確保する。
- 候補が破棄されたときは長さをゼロにして返す。容量の大きい順に 2 本まで残し、次の要求には大きい方を先に渡す。
  型の境界や先行辺、配列の外に伸びた辺の領域は引き継がない。成分の検査を保留した場合も元のグラフの配列は従来どおり空にする。
  入れ子の `solve_with` には別の保管場所があり、次のコンパイルへの持ち越しもない。
- [演算子の解決](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators.rs)では、
  値ポートの先行辺を一時的に移す表と効果行の配列が同じ要素型を使う。
  この表にも返却済みの空の配列を使える。除算の順序付けのための辺を加えて強連結成分を求め、
  その辺を取り除き、表から元の列へ同じ順序で先行辺を戻す。境界の走査中に先行辺が元の列から外れている点も同じ。

値と行のポート数を P、配列の外に格納した先行辺の数を E とすると、両配列の複製は引き続き O(P + E)。
演算子の表の作成と復元も引き続き値ポート数に比例する。空の配列の取り出しと容量の比較は定数時間。
要素の破棄には従来と同じ走査が必要になる。保管場所への参照が各列に一つ増え、
元のグラフが成分間で保持していた容量に加え、値と行でそれぞれ最大 2 本の空の配列が残る。
非常に大きい成分を早く処理した場合はその容量が宣言群の終了まで残り得る。

## コンパイル時間

ここからは割り当てを集計しないバイナリを使った。[全標本](measurements.jsonl)の `sample` 0 は予熱。
表は本測定の中央値（最小–最大）と、変更後の中央値を旧版の中央値で割った値から 1 を引いた増減率を示す。
最後の列は同じ組の旧版より短かった回数。

[計測器](../2026-12-27-manuscript-compile/paired_compile.py)が版ごとに
[プロセス](../2026-12-27-manuscript-compile/compile.rs)を一つ起動し、原稿と Prelude を保持して交互にコンパイルした。
各巡は予熱 1 組と本測定 3 組。組ごとに新旧の順を入れ替え、2 巡目は原稿の順と最初に実行する版も反転した。
本測定は各版が先に 3 回ずつ、計 6 組（`group` 1、2）。実行、組版と出力の照合は区間外。
CPU 時間は各プロセスの `getrusage` の差分で、親プロセス側の `child_cpu` は使わない。

### 既定の設定

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 経過 | 245.748（193.509–344.332） | 247.343（192.533–305.731） | +0.6% | 3/6 |
| 花とグラフ | ユーザー CPU | 200.427（190.366–208.283） | 197.144（192.338–224.330） | -1.6% | 2/6 |
| 花とグラフ | システム CPU | 48.258（0.440–144.023） | 37.049（0.000–111.112） | -23.2% | 4/6 |
| 格子路 | 経過 | 289.178（207.033–378.219） | 234.060（195.702–393.921） | -19.1% | 4/6 |
| 格子路 | ユーザー CPU | 221.082（182.373–236.395） | 203.469（195.681–234.113） | -8.0% | 4/6 |
| 格子路 | システム CPU | 79.736（0.000–143.336） | 33.155（0.000–159.111） | -58.4% | 4/6 |

### コンパイル時のページ設定

既定の条件では格子路のシステム CPU 時間が 0〜159 ms と変動し、1 巡目と 2 巡目で経過時間の増減が反転した。
そこで次節の PDF 作成の比較後、両版に `MIMALLOC_ALLOW_THP=0` を指定して同じ順で 2 巡を追加した（`group` 3、4）。
設定間では計測の時間帯が異なるため、各設定の中で新旧を比較する。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 経過 | 193.688（174.226–200.567） | 186.056（169.184–202.048） | -3.9% | 4/6 |
| 花とグラフ | ユーザー CPU | 179.640（173.971–200.464） | 182.000（169.121–187.990） | +1.3% | 3/6 |
| 花とグラフ | システム CPU | 4.134（0.000–20.066） | 2.042（0.008–16.180） | -50.6% | 3/6 |
| 格子路 | 経過 | 242.870（220.475–273.649） | 229.124（210.929–269.406） | -5.7% | 3/6 |
| 格子路 | ユーザー CPU | 222.192（208.776–251.107） | 211.254（204.688–246.085） | -4.9% | 4/6 |
| 格子路 | システム CPU | 18.013（3.921–31.650） | 13.942（0.000–24.246） | -22.6% | 4/6 |

## PDF 作成

[前回の計測](../2026-12-27-align-products/README.md)でシステム CPU 時間の変動が大きかったため、
[同じ計測器](../2026-12-27-align-products/pages.py)で THP の設定を分けた。
Linux の設定は `madvise`。既定では `MIMALLOC_ALLOW_THP` を未設定にし、無効の条件では子プロセスだけに `MIMALLOC_ALLOW_THP=0` を指定した。
製品や OS の設定は変更していない。

旧版と変更後の 2 版、既定と無効の 2 設定を組み合わせ、各条件を各順番で 1 回ずつ実行した。
最初の 4 条件を予熱とし、残りは条件ごとに 3 回（前回と同じ `group` 5）。
全体は `math_pdf --timings --flow` の起動から終了まで、コンパイルはその中で報告された区間、システム CPU はプロセス全体の値。

| 原稿 | 区間 | 旧版 ms | 変更後 ms | 増減 | 短縮した組 |
|---|---|---:|---:|---:|---:|
| 花とグラフ | 既定・全体 | 440.251（355.556–440.991） | 403.346（350.418–482.546） | -8.4% | 2/3 |
| 花とグラフ | 既定・コンパイル | 344.258（268.806–381.396） | 344.409（265.938–384.775） | +0.0% | 2/3 |
| 花とグラフ | 既定・システム CPU | 187.860（136.689–203.184） | 148.347（140.435–223.718） | -21.0% | 1/3 |
| 花とグラフ | THP 無効・全体 | 306.552（267.139–343.438） | 324.538（318.629–328.705） | +5.9% | 1/3 |
| 花とグラフ | THP 無効・コンパイル | 255.893（223.048–294.840） | 274.767（265.478–277.419） | +7.4% | 1/3 |
| 花とグラフ | THP 無効・システム CPU | 59.453（47.823–78.248） | 51.761（47.697–67.476） | -12.9% | 1/3 |
| 格子路 | 既定・全体 | 423.159（277.332–463.012） | 370.462（250.647–406.864） | -12.5% | 3/3 |
| 格子路 | 既定・コンパイル | 325.675（223.692–394.591） | 304.771（200.399–334.506） | -6.4% | 3/3 |
| 格子路 | 既定・システム CPU | 152.252（15.988–185.698） | 114.763（15.872–152.414） | -24.6% | 3/3 |
| 格子路 | THP 無効・全体 | 313.449（310.967–313.883） | 327.384（280.353–351.404） | +4.4% | 1/3 |
| 格子路 | THP 無効・コンパイル | 251.034（244.005–255.933） | 267.202（220.963–279.959） | +6.4% | 1/3 |
| 格子路 | THP 無効・システム CPU | 40.600（23.995–56.011） | 43.675（28.280–60.913） | +7.6% | 1/3 |

## 検証

- 同時に生きている候補の独立性、破棄した領域の再利用、次の成分の番号と境界、除算の一時的な依存辺と効果行の分離を検査した。
  単体テスト 171 件、`script_rows` 328 件、他の統合テスト 20 組 583 件、計 1,082 件が通った。中間版でも同じ範囲が通った。
  先に絞って実行した 3 件を含め、同じテストは重複して数えていない。既定で無効な計測 13 件は実行していない。
- [公開型と診断](../2026-12-27-align-products/inspect.rs)を比較し、正常例 3 件の型と実行結果、失敗例 5 件の原因と範囲が一致した。
  花とグラフと格子路で制御命令数（84,064 と 96,879）、警告、数式の文字列集合、公開型、実行時の組版命令を含めた記録も一致した。
  これらの原稿では警告、数式の文字列集合、公開型は空。
- PDF と HTML をバイト単位で照合した。花とグラフは 41,714 バイトと 39,132 バイト、格子路は 86,958 バイトと 135,161 バイトで新旧が一致した。
  描画の検査、ワークスペースと Wasm プレビューのビルド検査、整形、依存グラフの検査も通った。
  PDF の例と Wasm プレビューには、対象外の組版コードで未使用の項目への警告が残る。
  全テスト、実ブラウザ、Lean のビルドと公理監査、他の OS や CPU での検証は行っていない。

## 環境と計測の範囲

- Core i7-12700、WSL2、Linux 6.18.58.1 x86_64、Rust 1.100.1、release、mimalloc、Python 3.14.4。
  `YULANG_CACHE=off`。実時間の比較は論理 CPU 8 に固定した。計測器の各起動前に 4 秒連続で CPU 8 と 9 が各 15% 以下、全体の使用量が 5.2 コア未満になるまで待った。
- 探索には [システムアロケータを使うプログラム](alloc.rs) と Valgrind 3.26.0 の DHAT を使った。
  花とグラフを `c43d4bc8e3` と `ca2d91739b` で調べたが、両方とも制限時間（95 秒と 205 秒）で終了した。
  コンパイルは `rustc --edition 2024 -C opt-level=3` で下記と同様に依存先を指定し、
  実行は `timeout 205 taskset -c 12 valgrind --tool=dhat --num-callers=12 --dhat-out-file=profile.json ./heap examples/yumark_graphics/main.yu` とした（前者は 95 秒、24 フレーム）。
  後者の途中までの記録では、値ポート列の複製に帰属する要求量が 21,296,376 バイトあった。
  うち 10,961,856 バイトは `solve_body` 内の `solve_defaults` からの複製だった。
  外側の仮の検査と、既定引数の辺を切った内側の検査が同時に配列を必要とすることから、保管する本数を 1 本と 2 本で比較した。
  この探索は変更箇所を選ぶための部分記録であり、上表の比較からは除いた。
  標準ライブラリの更新を受けて比較の基準をそろえ直し、更新前の集計 2 回も除いた。
- 割り当てと時間を別々に測り、THP の設定の影響を分けて判断するため、許可済みの拡張枠で 90 起動、計時合計 600 秒を上限にした。
  計測器を含め計 68 起動（探索 2、割り当て集計 8、コンパイル 8 × 3、PDF 2 × 17）、合計 343.147 秒。
  ビルド、負荷待ち、別途行った出力の照合とテストは除く。

## 再現手順

この記録を追加したコミットのルートで、Linux、Bash、Rust、Python 3、TeX Live を使う。
論理 CPU の番号は環境に合わせて選ぶ。実測では旧版のビルド先からコンパイル済みの依存ライブラリを複製し、
`yu-core` は別々にビルドした。以下は空のディレクトリから始める手順。

```bash
set -eu -o pipefail
ulimit -s 65536
r=notes/verification/2026-12-27-inference-storage
q=notes/verification/2026-12-27-align-products
v=notes/verification/2026-12-27-manuscript-compile
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts" "$w/reversed"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
for version in before one after; do
  rev=9ec96917da
  if [[ $version == one ]]; then rev=2c56cd7ecb; fi
  if [[ $version == after ]]; then rev=3742407e82; fi
  git worktree add --detach "$w/$version" "$rev"
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" \
    cargo build -j 4 --locked --release -p yu-core --features syntax,pdf --example math_pdf)
  bin="$w/target-$version/release"
  dep=()
  for d in "$bin"/build/*/*/out; do dep+=(-L "dependency=$d"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$bin/build" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  rustc --cfg cpu --edition 2024 -C opt-level=3 "$v/compile.rs" "${dep[@]}" -o "$w/driver-$version"
  rustc --edition 2024 -C opt-level=2 "$q/inspect.rs" "${dep[@]}" -o "$w/inspect-$version"
  rustc --edition 2024 -C opt-level=3 "$r/count.rs" "${dep[@]}" -o "$w/count-$version"
  "$w/inspect-$version" > "$w/inspection-$version.txt"
  for task in graphics paths; do
    key="$w/$task-$version"
    src="examples/yumark_$task/main.yu"
    taskset -c 12 "$w/count-$version" "$src" > "$key.alloc"
    "$bin/examples/math_pdf" --flow "$src" "$key.pdf"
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
done
for task in graphics paths; do
  taskset -c 8 python3 -B "$q/pages.py" "$task" "$w"
done
for dir in "$w" "$w/reversed"; do
  tasks="graphics paths"
  if [[ $dir == "$w/reversed" ]]; then tasks="paths graphics"; fi
  for task in $tasks; do MIMALLOC_ALLOW_THP=0 taskset -c 8 python3 -B "$v/paired_compile.py" "$task" "$dir"; done
done
```

割り当ての集計には 3 版を使い、時間は旧版と最終版だけで比較する。2 巡目と 4 巡目は `before` と `after` が逆のバイナリを指す。保存時に `build` を元の版名へ戻し、巡を `group` に記録した。

### 回帰テストとビルド検査

```bash
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked -p yu-core --features syntax,pdf --lib -- script::rows:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- \
  arithmetic:: joins:: joined_ products:: product_defaults:: fields:: presence:: spreads:: defaults:: \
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
