# 直接適用後のリスト・合流点と構造照会

2026-12-31。旧 `2db0b876d0` と新 `7dfe65ba1b` の比較。
[前回](../2026-12-31-direct-ports/README.md)は値ポートを減らした一方で、
代表の更新と合流点の番号復元に仕事が増えた。今回はこの二重管理を通常の推論から除いた。

## 仕事の内訳

[設計と Lean の範囲](../../design/2026-12-31-single-list-table.md)に従い、
物理番号のポート自身に要素を置き、論理番号から所有者を引く表を一つ残す。
合流点の表にも物理番号を置いた。展開済みの要素や矢印の有無はポートを読む。
[積とバリアントの存在](../../design/2026-12-31-port-flags.md)には同じポートの
空きビットを使った。構造のないポートかという頻出の判定には四つの情報がそろう。
積のフィールドやバリアントの中身が必要になったときには従来の表を参照する。

[旧](full-prior.csv)と[新](full-updated.csv)を [43 本ごとに照合](check_counts.py)。
統計の実例 3 本、ストリーミングとフィットの実例 2 本、その他の実例 21 本、
`tools/script-time` の 4 本、生成した 13 本を用いた。前回の最終版の 32 指標も
全入力で今回の旧版と一致した。以下は計数用の debug ビルドでの合計。

| 操作 | 旧 | 新 | 減った入力数 |
|---|---:|---:|---:|
| リスト挿入の表操作 | 265,902 | 161,447 | 17 |
| リストの `entry` | 27,760 | 15,569 | 12 |
| 合流点の挿入 | 25,217 | 15,912 | 19 |
| 代表の探索 `Centers::root` | 432,237 | 312,859 | 17 |
| 代表の確定時に列挙した所有者 | 154,681 | 154,681 | 0 |
| 値ポートの生成 | 592,064 | 592,064 | 0 |
| `solve` | 13,404 | 13,404 | 0 |
| `check_bounds` | 15,047 | 15,047 | 0 |

挿入と `entry` は呼出数と旧版の複製先への追加操作との和。ハッシュの衝突や
再配置の回数は含めない。代表探索の減少数 119,378 は全入力で旧版のもう一つの表への
更新のための呼出数と一致した。これは代表探索の 27.62% に相当する。
ポートの大きさは両版とも 24 バイト。短い添字に収まらず退避した例はこの集合で 0 件。
退避の境界、最大の添字、短い値への上書きは単体テストで扱った。

## 負荷の比較

### 確保

[確保計数用の比較器](../2026-12-31-symbolic-opening/alloc.rs)を別にリンクした。
要求量には再確保の新しい要求全体が含まれる。常駐量と最大使用量は測っていない。

| 版 | 要求回数 | 要求バイト |
|---|---:|---:|
| [旧](alloc-prior.csv) | 8,584,451 | 1,050,058,370 |
| [新](alloc-final.csv) | 8,550,074 | 1,042,787,372 |

回数は 34,377 減（−0.40%）。21 本で減り、22 本は同じ。要求量は合計で 7,270,998
バイト減（−0.69%）。18 本で減り、13 本は同じ、12 本で増えた。減少は regression、
stationarity、pcatools に集中する。最大の増加は records の 8,191 バイト。
順序用の複製がなかった場合にも、合流点の表の各キーに物理番号を持たせる費用がある。

### 通常の型検査

Intel Core i7-12700、WSL2、rustc 1.100.1、release、機能 `syntax`。
キャッシュと計数を切り、入力と標準 Prelude を準備した後に `check_at` を繰り返す。
構文解析、依存先のリンク、推論、検査と結果の破棄が入る。両版を論理 CPU 10 に
固定した共有機で測った。前回の時計時間は基準値に使っていない。

[最初の 3 対](result.jsonl)の呼出スレッドの合計 CPU 時間差は中央値で −3.171%
（−3.676%～−0.551%）。一部の群で符号が割れ、差が小さいため同条件で
[2 対](extra.jsonl)を追加した。各実行の予熱 1 対を除いた 5 対を以下に示す。
各群の 1 周あたりの時間は ms。各列は中央値（最小～最大）。合計は各対で群を
1 周ずつ足した。最終列は各対で求めた `100 × (新 / 旧 − 1)` の要約で、
各版の中央値どうしの比と異なる。範囲は信頼区間ではない。

全体の CPU 時間は 5 対とも短くなった。対ごとの差の中央値は −0.649%。
20 群のうち 15 群で中央値が負、algebra と maps は 5 対とも負。
pcatools（＋4.568%）、branches（＋3.337%）、records（＋1.335%）、
fit（＋0.604%）、strings2（＋0.468%）の中央値は正で、いずれも範囲は 0 をまたぐ。
全体の経過時間差の中央値は −2.976%、範囲は −3.702%～＋3.248%。
共有機での小さい差であり、一般のプログラムの所要時間が確実に短縮したとは判断できない。

#### 呼出スレッドの CPU 時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 468.877 (426.788–508.922) | 462.927 (412.753–512.430) | -1.269 (-3.288–0.689) |
| regression | 473.795 (440.004–602.299) | 462.272 (424.175–555.669) | -6.633 (-9.055–5.061) |
| pcatools | 215.599 (201.377–259.134) | 212.146 (190.958–279.383) | 4.568 (-6.785–7.814) |
| stream | 14.019 (12.323–16.571) | 13.858 (12.541–16.402) | -1.150 (-6.426–1.925) |
| fit | 100.149 (90.913–116.419) | 96.577 (90.105–128.226) | 0.604 (-4.190–10.142) |
| examples | 19.978 (15.504–21.296) | 18.235 (15.342–23.805) | -4.428 (-9.145–13.010) |
| scripts | 1.228 (1.101–1.474) | 1.239 (1.031–1.371) | -3.259 (-7.040–0.893) |
| algebra | 4.312 (3.663–4.508) | 4.138 (3.596–4.409) | -3.035 (-6.023–-1.820) |
| branches | 4.771 (4.215–5.267) | 4.780 (4.243–5.976) | 3.337 (-4.620–13.456) |
| tuples | 3.639 (3.266–4.996) | 3.591 (3.297–4.893) | -1.323 (-2.065–0.964) |
| records | 3.982 (3.327–5.079) | 4.032 (3.407–4.522) | 1.335 (-10.957–2.409) |
| projections | 3.401 (2.806–3.803) | 3.291 (2.629–3.319) | -4.552 (-16.697–3.555) |
| calls | 3.357 (2.765–3.604) | 3.276 (2.865–3.657) | -0.100 (-3.294–3.622) |
| arrows | 1.804 (1.560–2.102) | 1.762 (1.516–2.061) | -1.958 (-4.435–2.171) |
| callbacks | 3.428 (2.702–3.953) | 3.197 (2.714–4.153) | -3.011 (-6.754–5.057) |
| callbacks2 | 1.888 (1.620–2.628) | 1.892 (1.563–2.136) | -3.377 (-18.721–0.202) |
| choices | 2.055 (1.685–2.405) | 2.020 (1.696–2.612) | -0.694 (-4.110–8.594) |
| maps | 2.162 (1.693–3.415) | 2.077 (1.602–2.801) | -4.259 (-17.997–-1.555) |
| processors | 3.120 (2.528–3.510) | 2.924 (2.463–3.955) | -5.291 (-8.283–12.706) |
| strings2 | 0.998 (0.862–1.422) | 1.003 (0.866–1.157) | 0.468 (-18.642–3.038) |
| sum | 1330.503 (1224.403–1565.885) | 1281.597 (1217.655–1555.725) | -0.649 (-3.676–-0.158) |

#### 経過時間

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 469.343 (426.849–509.047) | 463.017 (412.776–541.752) | -1.348 (-6.941–6.425) |
| regression | 473.854 (440.051–602.443) | 462.317 (424.237–555.711) | -6.625 (-9.054–5.060) |
| pcatools | 215.660 (201.384–259.155) | 212.220 (190.993–309.828) | 4.521 (-7.329–19.553) |
| stream | 14.034 (12.336–16.604) | 13.869 (12.554–16.414) | -1.172 (-6.464–1.930) |
| fit | 100.168 (90.931–130.476) | 96.626 (90.131–128.246) | -2.229 (-11.166–10.118) |
| examples | 19.994 (15.527–21.325) | 18.245 (15.360–23.855) | -4.442 (-9.203–13.168) |
| scripts | 1.230 (1.104–1.477) | 1.242 (1.033–1.374) | -3.274 (-7.004–0.923) |
| algebra | 4.317 (3.678–4.513) | 4.144 (3.600–4.422) | -3.024 (-6.022–-2.023) |
| branches | 4.780 (4.218–5.272) | 4.795 (4.246–5.982) | 3.342 (-4.655–13.467) |
| tuples | 3.647 (3.271–5.006) | 3.597 (3.302–4.909) | -1.366 (-1.942–0.921) |
| records | 3.988 (3.334–5.085) | 4.039 (3.410–4.528) | 1.315 (-10.963–2.279) |
| projections | 3.410 (2.811–3.808) | 3.298 (2.633–4.811) | -2.487 (-16.715–38.146) |
| calls | 3.362 (2.768–3.611) | 3.280 (2.869–3.661) | 0.160 (-3.315–3.633) |
| arrows | 1.809 (1.564–2.110) | 1.767 (1.520–2.065) | -2.165 (-4.275–2.326) |
| callbacks | 3.434 (2.707–3.980) | 3.214 (2.720–4.160) | -3.260 (-6.407–4.518) |
| callbacks2 | 1.893 (1.626–2.636) | 1.901 (1.567–2.140) | -3.121 (-18.801–0.419) |
| choices | 2.077 (1.689–2.410) | 2.038 (1.699–3.293) | 0.617 (-4.782–61.308) |
| maps | 2.173 (1.698–3.425) | 2.086 (1.605–2.826) | -4.212 (-17.481–-1.498) |
| processors | 3.127 (2.532–3.515) | 2.933 (2.467–3.964) | -5.300 (-8.341–12.777) |
| strings2 | 1.004 (0.872–1.430) | 1.010 (0.869–1.162) | -0.324 (-18.801–2.541) |
| sum | 1331.254 (1226.917–1566.358) | 1281.971 (1217.863–1617.241) | -2.976 (-3.702–3.248) |

### 命令数

時間差の小ささと群ごとのばらつきから、同じ実行ファイルを Callgrind 3.26.0 で各 1 回検査した。
20 群を 1 周ずつ実行し、起動や Prelude の準備、読込み、終了も含めた。
`Ir` は 6,307,660,008 → 6,241,140,160。66,519,848 命令減（−1.05%）。
以下は `callgrind_annotate` で各関数自身に計上された命令の抜粋である。
呼び出し先を含む費用や、インライン化によって別の関数に移った仕事は区別できない。

| 処理 | 旧 | 新 |
|---|---:|---:|
| `Centers::root` | 28,382,504 | 19,527,978 |
| `Centers::finish` | 7,540,011 | 9,652,554 |
| `Graph::original_lists` | 8,680,688 | 削除 |
| `Direct::centers` | 2,144,684 | 削除 |
| `Graph::leaf` | 5,197,524 | 159,346 |
| `Graph::initial_shapes` | 21,576,531 | 23,288,164 |
| `Graph::expand_shapes` | 105,333,298 | 102,379,337 |
| `Graph::resolve_operators` | 71,815,867 | 65,616,956 |
| `Classes::acyclic` | 51,341,922 | 51,337,464 |

[構造の展開](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)
では共有した型の骨格から、値の辺の両端に必要な子を作り直す。
具体化の前に共有できるのはどの部分かが次の課題になる。矢印の入力と出力で
制約の方向が違う。使用位置に固有の行や変換先を共有すると、異なる使い方からの要求が
混ざる。未展開の経路をまとめるには、何を観測したときにその位置を実体化するか、
循環の検査や探索予算に対して同じ結果になるかも含めて定める必要がある。

## 差分検査

[比較器](../2026-12-31-main-inference/probe.rs) の `--report` で、公開型の
有無を切り替えた通常検査、スクリプトの検査と実行、CPS コンパイルと実行を記録した。
警告、診断の範囲、表示内容も含む。旧版との比較はファイル全体のバイト一致で判定した。

| 入力 | 件数 | 拒否 | 同じ出力 | 同じ中断 | CPS 対象外 | 実行結果が異なる |
|---|---:|---:|---:|---:|---:|---:|
| 従来の比較集合 | 7,765 | 4,528 | 3,220 | 12 | 4 | 1 |
| [別名、列の深さと直接適用の位置](list_order.py) | 300 | 80 | 220 | 0 | 0 | 0 |

この表の出力と中断はスクリプトと CPS の間の比較。最後の二列は旧版でも同じで、
対象外が called0013、called0021、called0023、called0218、実行結果の差が receiver0647。
[既存の差](../2026-12-31-symbolic-opening/README.md#差分検査)は残る。
追加集合は 30 種類の式それぞれについて直接適用の位置と個数を 10 通りに変えた。
`any` との合流、順序を逆にした分岐、要素の取出しや型の不一致を含む。
旧版で物理番号の表を直接走査していた処理が任意の入力で同じ結果を与えるかは未証明。

別に、構造体を含む組の表示と、列の写像で範囲を組に含める次の二例も比較した。
それぞれ `Unsupported(FieldTail)`（61..74）と `Unsupported(ColonApplicationTail)`
（51..74）のまま。型検査から CPS の入口まで同じ拒否を記録した。原因の修正は行っていない。

```yu
struct pair {lo: int, hi: int}
my p = pair {lo: 1, hi: 2}
say: ([p], 0, p)
```

```yu
my xs = (0..<131).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> (x,(0..<2))
my (a,b) = ys[0]
say: b
```

別途、計測した 43 本の通常検査も両版で一致した。各記録の SHA-256 は以下の通り。

| 記録 | 行数 | SHA-256 |
|---|---:|---|
| 従来の比較集合 | 23,295 | `21a574bb8d41a3a5f92d126ae5f3cfb7b24b5dd30114ce0ace95da1ccf7d966d` |
| 追加集合 | 900 | `59b85e2f9e96fe167cd8e21012d4f5c7bec04685c0c19134ff5112e6496a93db` |
| 二例（pair.yu、range.yu） | 6 | `0807322e88b7e35fe3d450bbc341b34bd329c8c237aed6d0cf1c8d34c4b460fa` |
| 通常検査 | 43 | `2d64bb47f2960bad432114f0c6e17a9520edab0391089cd849772a394292f46b` |

## 回帰と監査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が通過。
  [通常の回帰集合](../2026-12-31-main-inference/README.md#回帰と監査)の
  `::syntax::` は 863 件成功、17 件は既定の対象外。結合 12 本で 1,783 件成功。
  既存の `Priced` と `letter` の未使用警告が出る。
- [Rust からの記録](../2026-12-31-direct-ports/README.md#rust-の記録を-lean-で再検査する)
  は一括実行時の可視性 1,594 例と、残り 7 ファイルの 681 例を
  `lake env lean --trust=0 -DwarningAsError=true` で再検査した。
- `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が通過。
  `ae6cddebb5` の核で Yulang の 171,497 宣言と SpecExamples の 41 宣言を監査した。
  最終版でも Lean CI の実行例 24 本が通過。
  これらの検査は Rust の推論全体の健全性を証明するものではない。

## 再現

[前回の再現手順](../2026-12-31-direct-ports/README.md#再現)と同じ入力生成・リンク・
計数・時間比較・命令数の手順を使う。Bash でリポジトリ直下から実行する。
旧版と新版を別々の worktree から順にビルドし、リンク後に出力先を再利用した。
下記は再現時の依存物の混同を避けるため出力先を分ける。

```bash
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
K=notes/verification/2026-12-31-single-list-table
V=notes/verification/2026-12-31-probe-sharing
prior=2db0b876d0f0f4ad7b5524a6de094bd10a96e4d0
final=7dfe65ba1bb68102a62ab3f95964f3d073753803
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
  "$tmp/$side" --report "$tmp"/order/*.yu > "$tmp/$side.order"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
  python3 -B "$K/work.py" "$dir"
  (cd "$dir" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
     --features syntax --example inference_work)
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$tmp/full-$side.csv"
done
cmp "$tmp"/{prior,final}.check
cmp "$tmp"/{prior,final}.all
python3 -B "$M/compare_reports.py" "$tmp"/{prior,final}.all
python3 -B "$K/check_counts.py" "$tmp"/full-{prior,final}.csv
cmp "$tmp"/{prior,final}.order
python3 -B "$M/compare_reports.py" "$tmp"/{prior,final}.order
python3 -B "$M/work.py" compare "$tmp"/alloc-{prior,final}.csv

time timeout 200s taskset -c 10 "$tmp/prior" --pair "$tmp/final" > "$tmp/result.jsonl"
time timeout 160s taskset -c 10 python3 -B "$N/extend.py" \
   "$tmp/result.jsonl" "$tmp/prior" "$tmp/final" > "$tmp/extra.jsonl"
python3 -B "$M/summary.py" "$tmp/result.jsonl" --extra "$tmp/extra.jsonl" --suite
python3 -B "$M/summary.py" "$tmp/result.jsonl" --extra "$tmp/extra.jsonl" --suite --wall
for side in prior final; do
  printf '%s 1\n' {0..19} | timeout 200s valgrind --tool=callgrind --cache-sim=no \
    --callgrind-out-file="$tmp/$side.ir" "$tmp/$side"
  callgrind_annotate --threshold=99.99 --auto=no "$tmp/$side.ir" > "$tmp/$side.annotate"
done
```

時間比較に 19.261 秒と 17.443 秒、各 2 ワーカーを使った。2 回目は Python が起動した。
命令数の計数は両版を並行して行い、約 56 秒を要した。確保回数や推論の処理数を数える
実行では時間を比較していない。
