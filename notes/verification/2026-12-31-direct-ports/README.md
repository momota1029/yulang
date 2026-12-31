# 関数の直接適用と値ポートの削減

2026-12-31。比較元は [記号による具体化](../2026-12-31-symbolic-opening/README.md) を含む
`71d54721df13c3e4fa5009374bf5c8bc1c3fee32`、比較先は
`ed1105ece32dcd2b602652b90aee117585de33bc`。
検査用の記録や計数を有効にしなくても、通常の推論で直接適用を使う。

## どの制約を消したか

`a | b <: c & d` のような制約の両側に複数の変数があるとき、
ある一点に届く下界の数だけを見てもその点を消せるとは限らない。
今回は、具体化した矢印 `A →[ρ] B` そのものを指す新鮮な点を消した。
その宣言のほかに点を参照する制約がなく、観測はすべて A、ρ、B から読める場合に限る。
解を両方向に移す条件は [DirectArrow](../../../lean/Yulang/DirectArrow.lean)、
番号の復元と実装の適用条件は [直接適用の設計](../../design/2026-12-31-direct-ports.md) に記した。

値ポート n 個のうち k 個が対象なら、以後ポート全体に一列ずつ確保する表は
n − k 個になる。入力と出力の型の展開、潜在行、引数の検査は同じだけ必要である。
元の矢印の走査は実ポートと k 個の省略の併合で線形。順序を観測する一部の表は
[構造探索順](../../design/2026-12-31-join-order.md) を保つために、
番号の変換に 1 キーあたり O(log(k + 1)) の追加探索を行い、配置を併存させる場合がある。
一般の推論全体の漸近上限を下げる結果ではない。

## 43 本での仕事量

[旧](../2026-12-31-symbolic-opening/full-updated.csv) と [新](full-updated.csv)。
旧計数は `330b0ce4ed` から比較元まで `crates/yu-core` の差分が無いことを確かめて再使用した。
[計数器](work.py) は別のソースコピーにだけ追加した。
[個別照合](check_counts.py) では各入力について旧ポート数が残存数と省略数の和に一致した。
共通の計数項目のうちポート生成以外の呼出回数は同じで、延べ要素数が増えたものはない。
計数器にない処理には適用できない。下表は延べ要素数である。

| 工程 | 変更前 | 変更後 |
|---|---:|---:|
| 本体の構築後 | 395,156 | 380,806 |
| 値ポート生成 | 609,127 | 592,064 |
| 行の生成 | 347,168 | 347,168 |
| 仮検査などの複製 | 957,361 | 934,899 |
| 制約解決 | 682,561 | 662,424 |
| 上下界の検査 | 974,683 | 950,392 |
| 掃引 | 1,150,398 | 1,123,171 |
| 数値の伝播 | 523,874 | 509,137 |
| 数値の伝播辺 | 229,499 | 229,499 |

省略は 43 本中 40 本で計 17,063 個（2.80%）。stationarity が 6,615、regression が
6,591、pcatools が 2,646。繰り返し多相関数を適用する calls は 2,195 → 1,810 である。
変換規則を宣言する 12_cast、ループ内の計算を行う mix と sum では省略はなかった。
一つの入力が何度もスケジュールされる場合を含む。ソース中の呼出式の個数とは異なる。

[値ポートの表現](../../design/2026-12-31-port-flags.md) を変更し、
この環境の `size_of::<Port>()` は 32 → 24 バイトになった。
生成数との積は 19,492,064 → 14,209,536 バイト（−27.10%）。
この積には配列の空き、領域の再利用、複製、矢印や補助表の費用が入らない。

## 確保の比較

各ファイルを一度検査した [確保の計数器](../2026-12-31-symbolic-opening/alloc.rs) で、
再確保は新しい要求量を丸ごと計上した。常駐量や最大使用量は測っていない。
初回版 `0caaa8709d` で回数が増えたので、複製先の順序表を変更時まで共有し、
各成分で空にした宣言の配列を再利用した。保留中の呼出は宣言の添字だけを持つ。

| 版 | 要求回数 | 要求バイト |
|---|---:|---:|
| [旧](alloc-prior.csv) | 8,549,603 | 1,053,942,443 |
| [初回](alloc-first.csv) | 8,595,811 | 1,051,498,678 |
| [最終](alloc-final.csv) | 8,584,299 | 1,050,057,729 |

旧版に比べると 42 本で要求量が減り、05_undet_all で 4 バイト増えた。
合計は 3,884,714 バイト減（−0.37%）。要求回数は初回版から 11,512 回減ったが、
旧版より 34,696 回多い（＋0.41%）。25 本で増え、10 本で減り、8 本は同じ。
ポートの大きさから推論全体の負荷を見積もることはできない。

## 通常の型検査にかかる時間

Intel Core i7-12700、WSL2、rustc 1.100.1。両版の release、機能 `syntax`、
キャッシュ無効、計数なし。両ワーカーを論理 CPU 2 に固定した。共有機のため排他ではない。
入力を読み込んで標準 Prelude を用意してから、新しいドライバで `check_at` を呼ぶ。
構文解析、依存先のリンク、推論、検査、結果の破棄が入る。

[3 対](result.jsonl) で合計の CPU 時間差の中央値が ＋0.41%、範囲が −3.00～＋1.07%
だったため、同条件で [2 対](extra.jsonl) を追加した。それぞれ先頭の予熱 1 対は除く。
各群は 1 周あたりの ms で、反復数の違いを補正する。列は中央値（最小～最大）を示す。
最終列は各対の比から求めた `100 × (新 / 旧 − 1)` の要約。各版の中央値どうしを割った値と
異なる。最終行は各対で全群の 1 周を合計してから求めた。範囲は信頼区間ではない。

合計の差は 0 をまたぐ。20 群中 18 群で CPU 時間差の中央値は正で、
processors は 5 対すべて遅かった。ポートが大きく減った calls も中央値で ＋2.69%。
一般の入力が速くなったとは判断できない。短い群ほど他の仕事の影響も大きい。
前段の別の計測回とは負荷が異なるので絶対時間を比較しない。

### 呼出スレッドの CPU 時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 399.662 (376.523–605.306) | 398.873 (381.013–486.781) | 0.358 (-28.884–2.037) |
| regression | 429.016 (385.625–515.928) | 410.740 (389.347–581.683) | 1.554 (-7.744–12.745) |
| pcatools | 189.112 (177.526–219.170) | 189.618 (177.039–273.050) | 6.510 (-7.177–24.584) |
| stream | 11.545 (10.909–12.347) | 12.310 (11.061–13.258) | 4.058 (-1.109–7.373) |
| fit | 87.267 (84.893–93.332) | 86.363 (78.528–88.686) | -4.565 (-7.498–0.861) |
| examples | 14.331 (13.778–16.016) | 14.475 (13.713–17.668) | 0.011 (-3.139–10.315) |
| scripts | 1.002 (0.924–1.069) | 1.041 (0.943–1.104) | 3.425 (-4.170–10.904) |
| algebra | 3.517 (3.351–3.585) | 3.510 (3.391–3.609) | 1.209 (-3.379–5.029) |
| branches | 3.905 (3.662–4.229) | 4.002 (3.809–4.153) | 4.012 (-4.113–7.978) |
| tuples | 3.113 (2.798–3.155) | 3.033 (2.850–3.379) | 1.006 (-4.338–7.082) |
| records | 3.203 (2.962–3.598) | 3.300 (3.050–3.505) | 2.978 (-4.337–3.639) |
| projections | 2.479 (2.314–2.734) | 2.522 (2.260–2.730) | -0.128 (-2.835–3.991) |
| calls | 2.716 (2.657–3.120) | 2.833 (2.672–3.230) | 2.691 (-1.626–6.614) |
| arrows | 1.439 (1.389–1.664) | 1.493 (1.382–1.705) | 0.323 (-1.781–10.678) |
| callbacks | 2.459 (2.301–2.947) | 2.533 (2.416–3.009) | 2.114 (-2.480–5.035) |
| callbacks2 | 1.467 (1.404–1.712) | 1.509 (1.389–1.746) | 2.631 (-9.875–9.703) |
| choices | 1.703 (1.551–2.020) | 1.744 (1.595–2.058) | 1.892 (-6.176–9.831) |
| maps | 1.550 (1.460–1.765) | 1.678 (1.441–1.851) | 3.191 (-3.098–11.873) |
| processors | 2.304 (2.114–2.690) | 2.428 (2.240–2.816) | 4.699 (1.068–5.939) |
| strings2 | 0.851 (0.712–0.883) | 0.852 (0.719–0.971) | 7.007 (-5.691–10.058) |
| sum | 1166.434 (1083.805–1485.845) | 1161.756 (1095.382–1430.200) | -0.401 (-3.745–1.068) |

### 経過時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 413.355 (376.555–605.620) | 399.631 (381.024–486.881) | -1.831 (-28.894–1.714) |
| regression | 429.327 (399.918–516.075) | 410.992 (391.647–612.765) | -2.068 (-6.710–18.736) |
| pcatools | 189.194 (177.553–219.470) | 189.644 (177.066–280.426) | 6.516 (-7.168–27.774) |
| stream | 11.560 (10.916–12.364) | 12.321 (11.067–13.287) | 4.030 (-1.121–7.470) |
| fit | 87.307 (84.909–94.120) | 86.381 (78.537–88.714) | -4.972 (-8.223–0.873) |
| examples | 14.389 (13.784–16.044) | 14.483 (13.722–17.701) | -0.011 (-3.402–10.330) |
| scripts | 1.005 (0.925–1.071) | 1.043 (0.943–1.105) | 3.380 (-4.154–10.821) |
| algebra | 3.521 (3.353–3.588) | 3.513 (3.394–3.612) | 1.236 (-3.402–4.913) |
| branches | 3.932 (3.666–4.242) | 4.010 (3.814–4.158) | 4.061 (-4.384–8.073) |
| tuples | 3.117 (2.801–3.159) | 3.044 (2.852–3.807) | 1.823 (-4.284–20.513) |
| records | 3.205 (2.964–3.604) | 3.303 (3.052–3.513) | 3.001 (-4.423–3.690) |
| projections | 2.486 (2.317–2.740) | 2.532 (2.262–2.734) | -0.199 (-3.011–4.151) |
| calls | 2.721 (2.661–3.125) | 2.835 (2.674–3.233) | 2.631 (-1.624–6.537) |
| arrows | 1.446 (1.392–1.668) | 1.499 (1.384–1.722) | 0.285 (-1.629–10.455) |
| callbacks | 2.461 (2.303–2.955) | 2.538 (2.419–3.013) | 1.936 (-2.527–5.040) |
| callbacks2 | 1.470 (1.408–1.716) | 1.514 (1.391–1.750) | 2.547 (-10.025–9.622) |
| choices | 1.707 (1.553–2.023) | 1.750 (1.598–2.068) | 2.184 (-6.330–9.867) |
| maps | 1.553 (1.463–1.768) | 1.680 (1.443–1.855) | 3.063 (-3.147–11.689) |
| processors | 2.309 (2.116–2.719) | 2.436 (2.246–2.822) | 4.694 (-9.025–6.131) |
| strings2 | 0.854 (0.713–0.886) | 0.856 (0.720–0.975) | 7.357 (-5.753–10.069) |
| sum | 1186.762 (1098.262–1486.791) | 1163.075 (1095.946–1469.305) | -1.176 (-2.606–0.289) |

### 命令数

同じ二つの実行ファイルで Callgrind 3.26.0 の `Ir` を一度ずつ記録した。
各版とも起動、Prelude、入力の読込みと終了を含み、同じ 20 群の各ファイルを一度検査した。
旧版 6,273,877,156、新版 6,308,616,993 で 34,739,837 命令増えた（＋0.55%）。
以下は `callgrind_annotate` の関数自身に計上された命令の抜粋。
インライン化やコード配置の影響があり、個々の差から実行時間の原因を断定できない。

| 処理 | 変更前 | 変更後 |
|---|---:|---:|
| `Classes::acyclic` | 54,777,650 | 51,341,922 |
| `Graph::finish_values_from` | 31,610,254 | 28,517,093 |
| `Centers::root` | 19,456,169 | 28,382,504 |
| `Graph::original_lists` | — | 8,680,688 |
| `Direct::centers` | — | 2,144,684 |

`Centers::finish` で順序保存用の表があれば同じ代表を両表に書く。
次に表を一つにするには、元の番号をキーにしたまま物理番号での照会と反復を実現する必要がある。
各挿入、既存キーに対する `entry`、代表の更新を一度ずつ行い、
表を列挙するときだけキーを逆引きする案がある。現在の表への直接参照をすべて追い、
形の検査に渡す反復順や変換一回の費用も再比較する必要がある。

## 差分検査

[共通の比較器](../2026-12-31-main-inference/probe.rs) による 7,765 件。
公開型を出す場合と出さない場合の `check_at`、`inspect_at`、プレビューの実行、
`compile_cps_at` と両実行を記録した。警告、診断の位置、出力も含めて旧版と
同じ 23,295 行になった。上記 43 本の通常検査の記録も一致した。

| 結果 | 件数 |
|---|---:|
| 拒否 | 4,528 |
| 同じ出力 | 3,220 |
| 同じ中断 | 12 |
| CPS 対象外 | 4 |
| スクリプトと CPS の実行結果が異なる | 1 |

最後の二行は既存の差である。対象外は called0013、called0021、called0023、called0218。
実行結果が異なるのは receiver0647。[前段の内訳](../2026-12-31-symbolic-opening/README.md#差分検査)
と同じで、この変更で解消していない。

## 回帰と監査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が通過。
  [従来の回帰集合](../2026-12-31-main-inference/README.md#回帰と監査) で
  `::syntax::` は 859 件成功、17 件は既定の対象外。結合 12 本は 1,783 件成功。
  `syntax` の構成で既存の `Priced` と `letter` の未使用警告が出る。
- Lean で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` が通過。
  Yulang の 171,330 宣言、SpecExamples の 41 宣言を監査した。
  CI の実行例 24 本を検査した。別に `RunRustDefaultTuple.lean` で
  辺の格納先が旧表現のままだった不一致を再現した。
  `9b5925c5e3` で生成器の読取り先を現行の `self.before[i]` とし、出力の一致を確認した。
- 元の行を表す `Option` の列挙が一段余計なリストまたは空を記録していたため、
  `9ae11112b9` で `visit` が読む辺をそのまま列挙した。検査側の命題は変更していない。
  3 形式の直接適用を含む入力を追加し、`check_visibility_traces` の単独実行
  1,614 件と一括実行 1,594 件の和集合 1,616 件を Lean で検査した。
  内部訪問順を含む記録は実行間でバイト一致しない。別の 7 ファイルでは計 681 件の
  `example` を検査し、領域の再利用前後でもファイルが一致した。
  これらは検査した有限例に対する結果である。

## 再現

[比較器](../2026-12-31-main-inference/probe.rs) と
[計数・追加標本の手順](../2026-12-31-symbolic-opening/README.md#再現) を共用する。
Bash でリポジトリ直下から実行する。計測時は両版を別の worktree から順にビルドし、
一方をリンクしてから出力先を再利用した。下記は再現時の依存物の混同を避けるため出力先を分けた。
検査結果や確保量にはファイル名や環境による差があり得る。

```bash
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
O=notes/verification/2026-12-31-direct-ports
V=notes/verification/2026-12-31-probe-sharing
prior=71d54721df13c3e4fa5009374bf5c8bc1c3fee32
final=ed1105ece32dcd2b602652b90aee117585de33bc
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
mkdir "$tmp/main" "$tmp/alloc"
cp "$M/probe.rs" "$tmp/compare.py" "$tmp/main/"
cp "$N/alloc.rs" "$tmp/alloc/probe.rs"
cp "$tmp/compare.py" "$tmp/alloc/"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
  files+=("$tmp/inputs/$label.yu")
done
for side in prior final; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  git archive "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu "$tmp"/diffs/*.yu \
    "$tmp"/fronts/*.yu "$tmp"/extra/*.yu "$tmp"/scales/mixed0*.yu > "$tmp/$side.all"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
  python3 -B "$O/work.py" "$dir"
  (cd "$dir" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
     --features syntax --example inference_work)
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$tmp/full-$side.csv"
done
cmp "$tmp"/{prior,final}.check
cmp "$tmp"/{prior,final}.all
python3 -B "$M/compare_reports.py" "$tmp"/{prior,final}.all
python3 -B "$O/check_counts.py" "$tmp"/full-{prior,final}.csv
python3 -B "$M/work.py" compare "$tmp"/full-{prior,final}.csv
python3 -B "$M/work.py" compare "$tmp"/alloc-{prior,final}.csv

time timeout 200s taskset -c 2 "$tmp/prior" --pair "$tmp/final" > "$tmp/result.jsonl"
time timeout 160s taskset -c 2 python3 -B "$N/extend.py" \
   "$tmp/result.jsonl" "$tmp/prior" "$tmp/final" > "$tmp/extra.jsonl"
python3 -B "$M/summary.py" "$tmp/result.jsonl" --extra "$tmp/extra.jsonl" --suite
python3 -B "$M/summary.py" "$tmp/result.jsonl" --extra "$tmp/extra.jsonl" --suite --wall
for side in prior final; do
  printf '%s 1\n' {0..19} | timeout 200s valgrind --tool=callgrind --cache-sim=no \
    --callgrind-out-file="$tmp/$side.ir" "$tmp/$side"
  callgrind_annotate --threshold=99.99 --auto=no "$tmp/$side.ir" > "$tmp/$side.annotate"
done
```

時間比較は 17.171 秒と 13.963 秒。各 2 ワーカー、2 回目は Python が起動した。
命令数は 39.504 秒と 39.717 秒の 2 プロセスを並行して実行した。
確保量と処理数の計数専用実行では時間を比較していない。

### Rust の記録を Lean で再検査する

同じ Bash セッションで実行する。内部記録は訪問順で変わるので各実行の記録をそのまま検査できる。
単独実行と一括実行の例の和集合を作る場合は、同じ import 部の後に各行の
`example` を重複なく一度ずつ並べる。

```bash
cat > "$tmp/open.yu" <<'YU'
our id x = x
my a = id 1
my b = id(a)
my c = id: b
say: (id true,c)
YU
export CARGO_TARGET_DIR="$tmp/tests" CARGO_PROFILE_TEST_DEBUG=0
export YULANG_VISIBILITY_INPUTS="$tmp/open.yu"
YULANG_VISIBILITY_REPORT="$tmp/Single.lean" \
  cargo test --locked --lib -p yu-core --features syntax -- check_visibility_traces
YULANG_VISIBILITY_REPORT="$tmp/Batch.lean" YULANG_SOURCE_REPORT="$tmp/Source.lean" \
YULANG_ORDER_INPUTS="$tmp/Order.lean" YULANG_PARTIAL_SEQUENCES="$tmp/Partial.lean" \
YULANG_SEQUENCE_REPORT="$tmp/Sequence.lean" YULANG_CENTER_REPORT="$tmp/Center.lean" \
YULANG_DISPATCH_REPORT="$tmp/Dispatch.lean" YULANG_COLLECTOR_REPORT="$tmp/Collector.lean" \
  cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
(
  cd lean
  lake build --wfail
  lake env lean --trust=0 Audit.lean
  lake env lean --trust=0 --run RunRustDefaultTuple.lean
  mapfile -t imports < <(sed -n 's/^import \(Fresh[.][a-zA-Z0-9]*\)$/\1/p' "$tmp/Collector.lean")
  lake build --wfail "${imports[@]}"
  for f in Single Batch Source Order Partial Sequence Center Dispatch Collector; do
    lake env lean --trust=0 -DwarningAsError=true "$tmp/$f.lean"
  done
)
```
