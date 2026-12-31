# 未解決の演算子の再走査と型検査全体の比較

2026-12-31。[設計と適用範囲](../../design/2026-12-31-operator-sharing.md)。
統合前の main からの累積で、[43 本の通常検査](#通常の型検査)の CPU 時間は
19.38% 短縮した。今回の二つの変更に限ると短縮は 0.60% で、三組のうち一組は増加した。
以下の三つのコミットはいずれも同じ main を土台とする。

| 識別子 | コミット | 内容 |
|---|---|---|
| control | `1f74072ae9` | 統合前の origin/main |
| before | `d21975c8fe` | [前回の変更](../2026-12-31-single-list-table/README.md)までの推論を main に統合 |
| final | `a77d4bf261` | 未解決演算子の差分計算と共有入力の葉の抽出を追加 |

## 計算量と検査範囲

二本の割り算の列を並べ、最初の二要求だけが入力を共有し、以降は直前の割り算の
出力を使う場合を考える。未解決の Div の入力と出力の間には仮の辺を残さない。
ある段の二要求をまとめると、二つの出力に双方向の辺が入る。次の段の要求が
入力を共有することは、その辺が入った後に分かる。

長さ n のこの例では旧版は一組ずつ要求を減らす。n 回の各走査で n 個以上の要求を
調べ直すので、要求の列を読むだけで Ω(n²) の仕事がある。
[本推論の差分版](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators/sharing.rs)
では最初の到達元を演算別に記録し、生存する先頭位置を同値類ごとに追う。
元の辺と新しく加わった辺を各演算で高々一度たどる。各段で一組しか消えない場合、
変更分の整列も一段あたり定数時間になる。演算をまたいで同じ入力ポートを直接使う
場合は従来の一般解法を使う。型推論全体の最悪計算量の評価は残る。

[グラフのテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators/sharing/tests.rs)
で深さ 8、128、2,048 の場合に、初期の 2n 本、入力の双方向 2n 本、
次の段で観測する出力の双方向 2(n−1) 本の和 6n−2 を確認した。
2,048 段では 12,286 本。64 段までは一般解法との照合も行った。
別に固定した乱数列で 768 個のグラフを調べた。閉路、死んだ供給元、複数の演算、
出力の共有、異なる演算の同一入力を含む。上限の再伝播の予約順と使用位置も比較した。

## ソースから発生した要求

[計数用の変更](shadow.py)を final の使い捨てのアーカイブにだけ施した。
通常の型検査で未解決要求が二つ以上残った各時点のグラフを複製し、旧・新の
まとめ方を両方適用する。残る要求、全ポートの順序付きの供給辺、使用位置、
除算の印、上限を再伝播する始点の列を照合した。両版で共通の一組の統合処理を使う。
複製や計数を入れた実行では速度を比較しない。

[記録](visits.csv)の `old` は旧版での生存判定の呼出回数。
`new` は差分版と一般解法への退避での生存判定の呼出回数。
差分版の初期要求は生存が既知なので、比較時にはその件数（`incremental` の units）を加える。
同一演算の繰り返しがないため省いた処理は `distinct`、全段で消えた要求は
`merged`、差分版で実際に統合した段は `group_waves` に記録した。
表の「調べた数」はこのように数えた要求の出発点と辺の終点の合計。
[集計](counts.py)は通常の 43 本と[演算の追加例](operators.py)を分けて行う。


| 集合 | 統合判定の回数 | 同じ演算なし | 差分版 | 旧で調べた数 | 新で調べた数 | 増減 |
|---|---:|---:|---:|---:|---:|---:|
| 通常 43 本 | 1,997 | 615 | 1,382 | 87,629 | 52,499 | −40.09% |
| 追加 120 本 | 120 | 0 | 120 | 249,684 | 33,720 | −86.49% |

通常の入力では 9 本で減少、34 本で同数。追加分は 117 本で減少、3 本で同数。
この集合には一般解法に退避した例がない。直接の別演算との重なりはグラフのテストで扱った。
通常の入力では差分版の 838 段で 1,940 件の要求を統合した。
到達範囲の計数は型検査全体の速度比にはならない。

追加例のうち、一つの公開関数が同じ引数から二列の割り算を作って組で返す例の
整数適用では次のようになった。型検査中にできたグラフの頂点数と辺は、
冒頭で扱った最小のグラフとは異なる。

| 列の長さ | 1 | 2 | 3 | 5 | 8 | 13 | 21 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 旧で調べた数 | 6 | 43 | 88 | 223 | 538 | 1,363 | 3,463 | 7,918 |
| 新で調べた数 | 6 | 18 | 28 | 48 | 78 | 128 | 208 | 318 |

## 通常の型検査

[比較器](../2026-12-31-main-inference/probe.rs)の `Prelude::check_at(..., false)`。
統計の実例 3 本、ストリーミングとフィット 2 本、その他の実例 21 本、
`tools/script-time` の 4 本、[生成した 13 本](../2026-12-31-main-inference/programs.py)
を 20 群に分ける。各プロセスで標準 Prelude と読み込んだソースを共有し、各回の
検査器を作り直す。起動、ファイルの読み込み、プログラムの実行は時間に含めない。
Intel Core i7-12700、論理 CPU 10 固定、rustc 1.100.1、release、syntax、
MiMalloc、キャッシュ無効。各群で順番を交替し、予熱一回の後に三組を採った。

各組について群ごとの時間を反復回数で割り、各入力を一度ずつ検査する時間を合計する。
時間は三組の中央値、増減は**同じ組での変化率の中央値**と最小・最大。
二つの比較は別に実施したため final 自身の時間にも差がある。

| 比較対象 | 指標 | 比較対象の時間 (ms) | final (ms) | 増減 | 最小から最大 |
|---|---|---:|---:|---:|---:|
| [control](control.jsonl) | スレッド CPU | 1,460.576 | 1,207.418 | −19.38% | −20.59% ～ −17.22% |
| control | 経過 | 1,463.195 | 1,207.703 | −19.51% | −20.59% ～ −16.92% |
| [before](before.jsonl) | スレッド CPU | 1,196.955 | 1,175.911 | −0.60% | −2.02% ～ +3.49% |
| before | 経過 | 1,197.428 | 1,177.924 | −0.47% | −2.04% ～ +3.57% |

control からの累積では CPU 時間の変化率の中央値が 20 群すべてで負になり、
うち 16 群で三組とも短縮した。stationarity、regression、pcatools の寄与が大きい。
この 3 群を除いて合計を計算し直すと −6.75%（−8.99% ～ −3.32%）。
さらに strings2 も除くと −3.87%（−5.42% ～ +0.19%）だった。

before と比べた今回の追加分は CPU 時間の変化率の中央値で 8 群が短縮、12 群が増加した。
algebra と branches は三組とも短縮、pcatools と processors は三組とも増加した。
pcatools は +3.69%（+1.58% ～ +8.48%）。三組の結果から今回の変更だけで
一般に速くなるとは判断できない。下に両比較の全群を掲載する。

### メモリの確保

[専用の計数器](../2026-12-31-symbolic-opening/alloc.rs)で同じ 43 本を各一回検査した。
再確保では新しく求めたサイズ全体を数える。最大使用量と常駐量は測っていない。

| 版 | 確保要求 | 要求バイト |
|---|---:|---:|
| [control](alloc-control.csv) | 11,075,260 | 1,509,702,984 |
| [before](alloc-before.csv) | 9,534,561 | 1,120,022,046 |
| [final](alloc-final.csv) | 9,425,679 | 1,106,961,428 |

control 比で回数は 14.89% 減、バイト数は 26.68% 減。
回数が増えたのは 4 本で、最大は calls の 877 回増。要求量が増えたのは
tuples の 7,845 バイト増だけ。before 比では回数が 1.14% 減、要求量が 1.17% 減。
18 本で両方が減り、回数が増えた入力はなく、要求量が増えたのは records の 1 バイトだけ。

### 実行命令数

Valgrind 3.26.0 の Callgrind で別途、各版一回ずつ同じ 20 群の全入力を一度検査した。
ここでは起動、読み込みと標準 Prelude の準備も含む。

| 版 | Ir |
|---|---:|
| control | 8,536,280,529 |
| before | 6,764,911,030 |
| final | 6,682,299,669 |

全体で control 比 21.72% 減、before 比 1.22% 減。before で一般の
`Requirements::group` に帰属した自己命令数は 3,898,352、final では集計に現れない。
一方で `Graph::expand_shapes` は 100,194,092 から 122,951,041 に増えた。
インライン化で集計先も変わるため、個別の差をそのまま処理の増減とはみなせない。

final でも `bindings::dependencies::walk::Walk::next` に 102,153,859、
`check_binding_patterns` と `check_written_type_names` の二つの
`visit_selected` にそれぞれ 78,796,881 と 70,235,009 の自己命令が残る。
これらは before でも同数だった。次に全体で調べる候補は、字句スコープや診断順を保ちながら
この複数回の構文木走査でどの頂点を共有できるかである。

## 照合と監査

[比較器の記録](../2026-12-31-main-inference/compare_reports.py)では、
公開型ありとなしの検査、診断、警告、スクリプトと CPS の実行を三版で比較した。
各集合の出力ファイルは三版でバイト単位で一致した。

| 集合 | 入力数 | 拒否 | 出力一致 | 同じ中断 | CPS 対象外 | 実行差 |
|---|---:|---:|---:|---:|---:|---:|
| 既存の生成集合 | 8,065 | 4,608 | 3,440 | 12 | 4 | 1 |
| 演算の追加例 | 120 | 40 | 80 | 0 | 0 | 0 |
| 別途照合した二例 | 2 | 2 | 0 | 0 | 0 | 0 |

右側は各版内での比較。`receiver0647.yu` は三版ともスクリプトが `1` を出力し、
CPS は `Err(Invalid)` で終わる。構造体を含む組の表示は `Unsupported(FieldTail)`
（61..74）、範囲を組に入れる写像は `Unsupported(ColonApplicationTail)`
（51..74）で三版とも検査時に拒否された。これらは未解決のままである。
通常 43 本でも型検査の結果を比較した。通常検査の出力には一時ディレクトリの絶対パスが
含まれるため、再現時は同じ実行内で照合する。

| 記録 | 行数 | 今回の SHA-256 |
|---|---:|---|
| all | 24,195 | `a1e8671aa29412565bd680ee1a0af92dfc416de0676b8f3fab556154cb9732fb` |
| joint | 360 | `e1d10e12362c10d005408b71edccd6b9d4b7988ef5e41e3f1682dcff69a64070` |
| shared | 6 | `0807322e88b7e35fe3d450bbc341b34bd329c8c237aed6d0cf1c8d34c4b460fa` |
| check | 43 | `a448aef2160e6dd94e76fb503ddcf562c6a9ecc65e98547571476b6a86924a6e` |

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が通過。
  既存の `Priced` と `letter` の未使用警告がある。
- yu-core の syntax を有効にした `::syntax::` の単体テストは 932 件成功、17 件は既定の対象外。
  下記の結合テスト 23 本で 2,057 件成功。
- `lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が通過。
  Yulang の 171,655 宣言、SpecExamples の 41 宣言を監査した。
  `OperatorSharing.resume_kept` は公理に依存せず、`SharedLeaves.leaves_eq` は
  `propext`、`Classical.choice`、`Quot.sound` に依存する。
  前者は到達表と生存者への写像の条件を置いた閉包の一致、後者は子の観測が一致する場合の
  葉の列の一致を述べる。Rust の推論全体と Lean の対応には未証明の部分がある。
- Lean CI の実行例 24 本も通過。[Rust からの記録](../2026-12-31-direct-ports/README.md#rust-の記録を-lean-で再検査する)
  についても可視性 1,594 例、他の 7 ファイル 681 例、WeakProducts の 20 例を
  `lake env lean --trust=0 -DwarningAsError=true` で再検査した。

## 全群の CPU 時間

各欄は中央値と範囲。時間は一群あたりのミリ秒。

### control と final

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 545.110 (514.881–547.331) | 432.653 (421.492–437.375) | -20.089 (-20.630–-18.138) |
| regression | 537.086 (519.503–571.163) | 429.171 (408.973–432.225) | -23.853 (-24.325–-17.388) |
| pcatools | 246.045 (220.562–256.128) | 192.263 (187.022–199.878) | -21.962 (-23.988–-12.830) |
| stream | 13.505 (12.871–14.257) | 12.718 (11.618–13.196) | -7.446 (-9.733–-5.828) |
| fit | 87.876 (85.645–98.308) | 89.157 (83.783–96.548) | -1.790 (-4.657–4.100) |
| examples | 16.464 (15.725–16.949) | 15.332 (15.004–15.958) | -5.845 (-6.878–-4.584) |
| scripts | 1.078 (0.979–1.165) | 1.030 (0.973–1.152) | -1.160 (-4.466–-0.618) |
| algebra | 3.493 (3.261–3.617) | 3.100 (3.010–3.137) | -13.826 (-14.292–-3.819) |
| branches | 4.365 (4.198–5.028) | 3.925 (3.797–4.504) | -10.071 (-10.420–-9.550) |
| tuples | 3.244 (3.102–3.611) | 3.101 (3.075–3.610) | -0.867 (-4.410–-0.009) |
| records | 3.636 (3.510–3.792) | 3.355 (3.186–3.589) | -7.742 (-9.228–-5.357) |
| projections | 2.856 (2.604–2.884) | 2.691 (2.651–2.817) | -1.348 (-8.062–3.338) |
| calls | 2.865 (2.782–3.030) | 2.956 (2.739–2.960) | -1.516 (-2.449–3.303) |
| arrows | 1.584 (1.556–1.584) | 1.553 (1.545–1.581) | -0.711 (-1.964–-0.180) |
| callbacks | 2.772 (2.644–3.061) | 2.600 (2.513–2.785) | -6.201 (-9.025–-4.955) |
| callbacks2 | 1.671 (1.631–1.878) | 1.571 (1.426–1.740) | -7.363 (-12.569–-6.003) |
| choices | 1.920 (1.834–1.967) | 1.740 (1.700–1.796) | -7.329 (-11.513–-6.446) |
| maps | 1.866 (1.660–1.890) | 1.686 (1.653–1.828) | -3.294 (-11.394–1.573) |
| processors | 2.669 (2.568–2.868) | 2.480 (2.464–2.750) | -4.116 (-7.684–-3.408) |
| strings2 | 6.341 (5.978–7.105) | 0.879 (0.847–1.083) | -85.836 (-86.139–-84.762) |
| sum | 1460.576 (1460.460–1520.518) | 1207.418 (1177.515–1209.009) | -19.380 (-20.592–-17.217) |

### before と final

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 425.036 (423.220–481.217) | 417.671 (413.258–483.934) | -1.311 (-2.771–0.565) |
| regression | 440.795 (417.110–483.292) | 418.645 (418.596–508.328) | 0.356 (-5.025–5.180) |
| pcatools | 194.606 (185.819–197.122) | 197.678 (192.672–213.846) | 3.688 (1.579–8.484) |
| stream | 12.005 (11.909–12.827) | 12.052 (11.708–12.295) | -2.473 (-4.150–1.205) |
| fit | 86.776 (85.357–87.517) | 86.891 (85.000–87.805) | 0.132 (-2.876–2.869) |
| examples | 14.480 (14.272–14.901) | 14.743 (14.137–15.426) | 1.812 (-5.123–8.086) |
| scripts | 1.052 (1.037–1.053) | 1.066 (1.031–1.070) | 1.183 (-0.590–1.760) |
| algebra | 3.694 (3.375–3.762) | 3.084 (3.033–3.288) | -12.586 (-16.522–-10.133) |
| branches | 3.918 (3.810–3.989) | 3.770 (3.670–3.870) | -3.661 (-3.774–-2.980) |
| tuples | 3.108 (3.053–3.873) | 3.192 (2.939–3.259) | -3.759 (-15.851–2.712) |
| records | 3.256 (3.221–3.262) | 3.217 (3.197–3.364) | -0.741 (-1.195–3.130) |
| projections | 2.697 (2.665–2.926) | 2.704 (2.684–2.709) | -0.467 (-7.403–1.460) |
| calls | 2.781 (2.671–2.804) | 2.773 (2.729–2.956) | 3.848 (-2.670–6.278) |
| arrows | 1.549 (1.405–1.561) | 1.519 (1.467–1.694) | 4.418 (-2.703–9.385) |
| callbacks | 2.787 (2.628–2.831) | 2.768 (2.673–2.829) | 1.489 (-5.572–5.310) |
| callbacks2 | 1.713 (1.477–1.735) | 1.674 (1.528–1.687) | -2.322 (-2.775–3.430) |
| choices | 1.646 (1.614–1.722) | 1.661 (1.623–1.678) | 0.538 (-3.526–1.887) |
| maps | 1.629 (1.536–3.065) | 1.552 (1.538–3.168) | 0.989 (-5.597–3.354) |
| processors | 2.422 (2.405–4.090) | 2.511 (2.490–4.091) | 3.513 (0.018–3.656) |
| strings2 | 0.836 (0.812–0.859) | 0.847 (0.797–0.860) | 0.097 (-1.864–1.305) |
| sum | 1196.955 (1183.052–1310.581) | 1175.911 (1172.765–1356.266) | -0.604 (-2.021–3.486) |

## 再現

リポジトリのルートで実行する。結合テストは以下の対象を選んだ。

```bash
cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast --test script_rows --test script_lists --test script_methods \
   --test script_order --test script_casts --test script_poly \
   --test script_arrays --test script_weak --test script_shape_diagnostics \
   --test script_apply --test script_patterns --test script_handlers \
   --test scalar_choice_bindings --test tuple_choice_bindings --test reference_member_selection \
   --test cli_realms --test script_choice --test role_demand \
   --test role_receiver_constructors --test role_receiver_patterns --test script_operation_callbacks \
   --test script_reference_annotations --test union_roles -- --test-threads=3
```

比較には Linux の Bash、Python 3、Valgrind と Callgrind を用いる。次の手順は
三つのコミットを一時ディレクトリに展開する。計数用の変更を加えるのは通常版の
比較器をリンクした後の一時ディレクトリだけである。CPU 番号は実行環境に合わせる。

```bash
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
K=notes/verification/2026-12-31-single-list-table
L=notes/verification/2026-12-31-operator-sharing
V=notes/verification/2026-12-31-probe-sharing
control=1f74072ae9fc22a07aaccf3ab3d69bdb76987fb9
before=d21975c8fe5ca6239bed2ae83f2b4581e346d052
final=a77d4bf261e5b54d7fb7219851f31f51f87187d0
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$V/cases.py" "$tmp"
python3 -B "$M/programs.py" "$tmp/inputs"
python3 -B "$M/differential.py" "$tmp/diffs"
python3 -B "$M/frontiers.py" "$tmp/fronts"
python3 -B "$N/chains.py" "$tmp/scales"
python3 -B "$N/boundaries.py" "$tmp/extra"
python3 -B "$K/list_order.py" "$tmp/order"
python3 -B "$L/operators.py" "$tmp/joint"
mkdir "$tmp/main" "$tmp/alloc" "$tmp/shared"
cat > "$tmp/shared/pair.yu" <<'YU'
struct pair {lo: int, hi: int}
my p = pair {lo: 1, hi: 2}
say: ([p], 0, p)
YU
cat > "$tmp/shared/range.yu" <<'YU'
my xs = (0..<131).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> (x,(0..<2))
my (a,b) = ys[0]
say: b
YU
cp "$M/probe.rs" "$tmp/compare.py" "$tmp/main/"
cp "$N/alloc.rs" "$tmp/alloc/probe.rs"
cp "$tmp/compare.py" "$tmp/alloc/"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
  files+=("$tmp/inputs/$label.yu")
done
for side in control before final; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  git archive "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu "$tmp"/diffs/*.yu \
    "$tmp"/fronts/*.yu "$tmp"/extra/*.yu "$tmp"/scales/mixed0*.yu "$tmp"/order/*.yu > "$tmp/$side.all"
  "$tmp/$side" --report "$tmp"/joint/*.yu > "$tmp/$side.joint"
  "$tmp/$side" --report "$tmp"/shared/*.yu > "$tmp/$side.shared"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
done
for side in control before; do
  cmp "$tmp/$side.check" "$tmp/final.check"
  for sample in all joint shared; do
    cmp "$tmp/$side.$sample" "$tmp/final.$sample"
    python3 -B "$M/compare_reports.py" "$tmp/$side.$sample" "$tmp/final.$sample"
  done
  python3 -B "$M/work.py" compare "$tmp/alloc-$side.csv" "$tmp/alloc-final.csv"
done
python3 -B "$L/shadow.py" "$tmp/source-final"
(cd "$tmp/source-final" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
   --features syntax --example inference_work)
"$tmp/target-final/debug/examples/inference_work" "${files[@]}" "$tmp"/joint/*.yu > "$tmp/full.csv"
grep -E '(^case,|,(old|new|distinct|incremental|merged|group_waves),)' "$tmp/full.csv" >"$tmp/visits.csv"
python3 -B "$L/counts.py" "$tmp/visits.csv"

for side in control before; do
  timeout 200s taskset -c 10 "$tmp/$side" --pair "$tmp/final" >"$tmp/$side.jsonl"
  python3 -B "$M/summary.py" "$tmp/$side.jsonl" --suite
  python3 -B "$M/summary.py" "$tmp/$side.jsonl" --suite --wall
done
for side in control before final; do
  printf '%s 1\n' {0..19} | timeout 200s valgrind --tool=callgrind --cache-sim=no \
    --callgrind-out-file="$tmp/$side.ir" "$tmp/$side"
  callgrind_annotate --threshold=99.99 --auto=no "$tmp/$side.ir" > "$tmp/$side.annotate"
  tail -n 1 "$tmp/$side.ir"
  grep -E 'Requirements>::group|Graph>::expand_shapes|Walk>::next|visit_selected' "$tmp/$side.annotate" || true
done
```
