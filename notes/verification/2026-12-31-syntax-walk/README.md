# 型検査で親をたどり直す回数と同じ本体の読み直しを減らす

2026-12-31。[設計と適用範囲](../../design/2026-12-31-syntax-walk.md)。
[前回の比較](../2026-12-31-operator-sharing/README.md)を終えた main の
`750b3388c6` を control、今回の `e6a1d4eda0` を final とする。
過去の累積短縮率は含めない。通常の 43 本で依存走査の頂点数は 16.54% 減り、
型検査を 1 巡する命令数は起動込みで 1.15% 減った。対ごとの CPU 時間変化率の中央値は
+0.44% で、全体が速くなったとは判断できない。

## 何が二次から一次に変わったか

- 各型注釈などから親を繰り返したどると、深さ h に対して 1 箇所最大 O(h)、
  注釈が連なると全体で O(h²) になる。親の判定を子に渡すと、根の初期化後の
  文脈の更新は頂点ごとに定数回で済む。型名と束縛パターンの候補を一緒に拾い、
  検査と失敗の順番は項目ごとに保つ。
- 局所宣言を n 段入れ子にし、外側から順に各本体の自由参照を求めると、各部分木の
  読み直しだけで二次になる。新しい検査器は最初の走査で参照を一列に記録し、
  本体ごとの範囲と名前が見える深さから後続の問い合わせに答える。既定値に入るときは
  有効な外側の束縛を引き継ぐ。要求された種類の情報が記録されていない場合は直接走査する。
  列と索引の構築は記録数に対して線形。各問い合わせには別途、区間の探索と結果を返す費用がかかる。

[単体テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/dependencies/projection/tests.rs)
では、パーサで作った一段分の木を繰り返し合成し、自由参照のない場合に
同じ木で両方式を照合した。段数を増やして一次と二次を区別し、パーサの深さ制限と
切り分ける。直接走査の総訪問数は `5n(n+1) + 2(n+1)`、共有版は `10n + 2`。
これは依存走査の頂点数であり、全処理の時間比ではない。

| 段数 | 1 | 8 | 32 | 64 | 128 | 256 |
|---|---:|---:|---:|---:|---:|---:|
| 直接走査 | 14 | 378 | 5,346 | 20,930 | 82,818 | 329,474 |
| 共有版 | 12 | 82 | 322 | 642 | 1,282 | 2,562 |

[ソースからの追加例](inputs.py)は深さ 1、2、4、8、12、16、20、32、64 の 8 系列。
全系列で検査できる 20 までの 56 本を計数した。深さ 32 と 64 も後述の出力比較に残した。
以下は実際の型検査での値。各欄は control → final で、最後の行のみ final の値。

| 対象 | 4 | 8 | 16 | 20 |
|---|---:|---:|---:|---:|
| 式中で list 型を入れ子にしたときの 2 箇所の祖先検査の反復数 | 135 → 0 | 391 → 0 | 1,287 → 0 | 1,927 → 0 |
| 閉じた局所宣言の依存走査の訪問数 | 110 → 42 | 378 → 82 | 1,394 → 162 | 2,142 → 202 |
| 各段で外部名を読む場合の訪問数 | 110 → 42 | 378 → 82 | 1,394 → 162 | 2,142 → 202 |
| 各段で外部名を読む場合の再利用時の参照候補数 | 10 | 36 | 136 | 210 |

最後の行は n(n+1)/2。外部名が全段で可視なら、各宣言に返す参照の総数自体が二次になる。
この表の 0 は旧実装で数えたループを削除したことを表す。新たに親から状態を渡す操作、
他の箇所で祖先を調べる費用、名前別の優先度付きキューやカーソルの費用は含まない。

## 通常の入力での仕事量

[計数用の変更](work.py)を両版の使い捨てコピーに適用した。
[control](control.csv) と [final](final.csv) は 43 本の通常入力と上記の 56 本。
[集計](counts.py)で[既存の 18 指標](../2026-12-31-main-inference/work.py)の回数と
処理量が 99 本それぞれで一致した。再利用のつど同じ構文位置から直接読み直し、
参照の位置・順序・重複、修飾と再帰の有無、型注釈と選択パターンを照合した。
照合分の回数は集計から外した。計数・照合用のコードは時間と命令数を測る版には入れていない。

| 43 本の合計 | control | final | 差 |
|---|---:|---:|---:|
| `sparse` による頂点の訪問 | 2,162,744 | 1,429,958 | −33.88% |
| 依存走査に入った本体数 | 13,352 | 10,909 | −18.30% |
| 依存走査での頂点の訪問 | 696,516 | 581,339 | −16.54% |
| 旧版での 2 箇所の祖先検査の反復 | 122,680 | 0 | −122,680 |

最初の行は 15 本で減少、28 本で同数。依存走査の訪問は 7 本で減少、36 本で同数。
両者の計数範囲は異なる。索引に 17,078 件を保存し、2,443 回の再利用時に
2,930 区間の最小値、21,110 件の葉の要素を調べ、引数名の除外前で 19,647 件を渡した。
通常入力では葉で調べた要素数は区間長の総和と同じで、最小値による枝刈りはなかった。
追加 56 本では 252 回再利用し、対象 1,896 件のうち 1,796 件を葉で調べた。

特に大きい統計 3 本で 2,144 回、`22_variable_fit` で 294 回を再利用した。
局所宣言を繰り返し検査しない入力には、この分の効果はない。

[別の割り当て計測器](../2026-12-31-symbolic-opening/alloc.rs)を使って、
同じ 43 本を一度ずつ検査した。[control](alloc-control.csv) と
[final](alloc-final.csv) の合計で、割り当て要求は 9,425,594 → 9,295,137 回
（−1.38%）、要求量は 1,106,961,195 → 1,092,765,423 バイト（−1.28%）。
再割り当ては要求後のサイズを数える。常駐量やピークではない。
要求回数が減ったのは 15 本、同数は 20 本、増えたのは 8 本。
要求量は 12 本で増え、最大は `callbacks` の 519 回、130,380 バイト増だった。

## 型検査全体の比較

[比較器](../2026-12-31-main-inference/probe.rs)で `Prelude::check_at(..., false)`
を使う。統計の実例 3 本、ストリーミングとフィット 2 本、他の実例 21 本、
`tools/script-time` の 4 本と[生成した 13 本](../2026-12-31-main-inference/programs.py)
で 20 群、計 43 本。各プロセスで標準 Prelude と読み込んだソースを共有し、
検査器は毎回作り直す。Intel Core i7-12700、rustc 1.100.1、release、
syntax、MiMalloc、キャッシュ無効。

Callgrind 3.26.0 で各群を 1 回ずつ検査すると、プロセス全体の Ir は
6,682,628,214 → 6,605,769,666（−1.15%）。起動、読み込み、終了も含む。
たとえば旧版の束縛・型名候補を訪問する 2 関数の自己命令数は
78,796,881 と 70,235,009、新版の一括走査は 95,785,141 だった。
一方 `project_tree::<false>` は 94,604,764 → 100,131,449 に増えた。
インライン展開や関数境界が変わるため、各関数の差をそのまま処理単位の差とはみなせない。

[時間の記録](control.jsonl)では両プロセスを論理 CPU 2 に固定し、各群で順序を交替した。
起動と読み込みを除き、予熱 1 組の後に 3 組を計測した。各群の時間を反復回数で割って
1 巡の時間を合算した。表はスレッド CPU 時間の中央値と最小・最大（ms）。
増減は各組での変化率の中央値と最小・最大であり、時間の中央値同士の比とは異なる。

| case | baseline | candidate | paired Δ (%) |
|---|---:|---:|---:|
| stationarity | 1010.552 (931.244–1012.842) | 957.857 (817.828–959.592) | -5.429 (-12.179–-5.043) |
| regression | 872.247 (770.816–873.593) | 873.167 (854.437–921.522) | 5.649 (-2.193–13.278) |
| pcatools | 391.566 (351.281–438.912) | 383.495 (364.030–431.668) | 3.629 (-12.626–10.241) |
| stream | 26.212 (24.202–32.394) | 31.189 (24.264–36.771) | 13.512 (0.257–18.988) |
| fit | 236.715 (177.978–276.479) | 200.070 (171.821–241.900) | -12.507 (-15.481–-3.459) |
| examples | 33.962 (33.295–38.893) | 35.566 (30.862–42.463) | 6.821 (-9.127–9.179) |
| scripts | 2.296 (1.840–2.339) | 2.068 (1.957–2.544) | 6.374 (-9.900–8.769) |
| algebra | 5.460 (5.010–6.881) | 5.795 (4.775–6.540) | -4.947 (-12.557–15.660) |
| branches | 8.992 (7.834–9.254) | 8.332 (7.454–8.994) | -4.855 (-7.339–-2.811) |
| tuples | 6.379 (6.073–6.561) | 6.218 (6.125–6.671) | 2.394 (-6.647–4.581) |
| records | 6.966 (6.334–7.176) | 7.201 (6.285–7.285) | 4.582 (-12.412–13.679) |
| projections | 5.698 (5.229–7.165) | 5.856 (5.833–7.114) | 2.780 (-0.711–11.560) |
| calls | 6.948 (5.154–7.209) | 6.297 (5.423–7.543) | 4.633 (-9.367–5.222) |
| arrows | 3.145 (3.100–4.259) | 3.686 (3.346–4.473) | 7.934 (5.025–17.195) |
| callbacks | 5.040 (4.981–6.252) | 4.842 (4.522–6.059) | -3.939 (-9.210–-3.088) |
| callbacks2 | 3.600 (2.759–3.755) | 3.790 (3.125–4.012) | 6.826 (5.279–13.273) |
| choices | 4.208 (3.635–4.649) | 4.198 (3.611–4.405) | -0.665 (-9.692–4.677) |
| maps | 3.917 (3.456–4.272) | 3.930 (3.340–4.003) | -3.361 (-6.297–0.331) |
| processors | 5.574 (5.474–6.367) | 5.878 (5.183–5.970) | -5.313 (-7.669–7.112) |
| strings2 | 2.219 (1.842–2.481) | 2.218 (1.953–2.733) | 6.057 (-0.024–10.129) |
| sum | 2605.278 (2441.344–2698.344) | 2491.837 (2388.006–2710.251) | 0.441 (-8.340–2.068) |

全 20 群の対ごとの CPU 時間変化率は −8.340%、+2.068%、+0.441%。
経過時間は中央値が 2,613.392 → 2,498.039 ms、対ごとの変化率の中央値は
+0.500%（−8.314% ～ +2.138%）。同じ機械上で別の作業も動いていた。
**全体の時間短縮はこの比較では確認できない**。CPU 時間の変化率が中央値で負だったのは
8 群で、うち 4 群は 3 組とも短縮した。特に大きい統計 3 本を外すと残りの 40 本で
−6.253%（−8.100% ～ −3.140%）だった。この集計には `fit` の影響が大きい。

3 組とも CPU 時間が増えた 3 群だけを取り出し、同じ順で 1 回ずつ
`check_at` の入口と出口で Callgrind の区間を区切った。

| 群 | control Ir | final Ir | 増減 |
|---|---:|---:|---:|
| stream | 80,315,193 | 80,484,229 | +0.21% |
| arrows | 14,384,186 | 14,479,162 | +0.66% |
| callbacks2 | 13,129,221 | 13,206,967 | +0.59% |

この 3 群では命令数も増えた。特に後ろの 2 群は参照の再利用が 0 回で、
索引を準備しても走査を省けなかった。命令数だけでは、時間の増加幅の原因や
他の入力での回帰の有無までは分からない。

比較に使用したのは計 7 プロセス、実時間で合計約 4 分半。
control と中間版 `5264dbff17` の並列での命令計数、final の命令計数、
時間比較の親子 2 プロセス、上記 3 群の追加計数 2 プロセスを含む。
中間版の Ir は 6,593,321,200 だった。既定値のある深い入れ子で読み直しが残るため、
既定値を扱い注釈列も分離した final を採用した。

## 出力の照合

通常 43 本の `--check` と追加分の `--report` について、両版の出力をバイト単位で
照合し、すべて一致した。後者は公開・非公開の検査、型と警告、診断、実行結果と出力、
CPS 変換・実行を含む。[集計の分類](../2026-12-31-main-inference/compare_reports.py)は
同じ版の中での通常実行と CPS の関係を表す。入力集合間で同一のソースを除く操作は行っていない。

| 集合 | 本数 | 拒否 | 同出力 | 同じ中断 | CPS 対象外 | 実行差 |
|---|---:|---:|---:|---:|---:|---:|
| 既存 all | 8,065 | 4,608 | 3,440 | 12 | 4 | 1 |
| 演算子 joint | 120 | 40 | 80 | 0 | 0 | 0 |
| 深さ・束縛・既定値・診断順 walk | 161 | 79 | 82 | 0 | 0 | 0 |
| 実行系からの共有例 shared | 2 | 2 | 0 | 0 | 0 | 0 |

`receiver0647.yu` の通常実行で 1 を出力し CPS が `Err(Invalid)` となる差は両版で同じ。
共有例も `Unsupported(FieldTail)` の 61..74 と `Unsupported(ColonApplicationTail)` の
51..74 のまま。新しい深さの例 72 本中 11 本は両版で構文エラーとなった。
これらを型検査の成功例に数えていない。

## テストと証明範囲

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が成功。
  構文関連の単体テストは 942 件成功、17 件無視、298 件対象外。
  結合テストは下記の 27 対象で 2,318 件成功、1 件無視。全機能の全テストは実行していない。
- Lean のビルド、許可公理の監査と [CI](../../../.github/workflows/lean.yml) の実行例 24 件が成功。
  追加した 26 件の監査対象の公理依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  [SiteContext](../../../lean/Yulang/SiteContext.lean) は祖先判定と固定した候補列での診断順、
  [ReadProjection](../../../lean/Yulang/ReadProjection.lean) と
  [ReadDefaults](../../../lean/Yulang/ReadDefaults.lean) は与えられた束縛と参照列での
  範囲・遮蔽・既定値・副情報の扱いを検証する。正しい最小値を持つ索引を仮定する。
  Rust での候補の列挙、索引の構築、型推論全体の健全性と計算量はこの証明の範囲外。

```bash
set -eu
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
export RUST_MIN_STACK=33554432 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
cargo test --locked --lib -p yu-core --features syntax -- bindings::dependencies::projection::tests::nested_closed_bodies --nocapture
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast --test script_rows --test script_lists --test script_methods \
   --test script_order --test script_casts --test script_poly \
   --test script_arrays --test script_weak --test script_shape_diagnostics \
   --test script_apply --test script_patterns --test script_handlers \
   --test scalar_choice_bindings --test tuple_choice_bindings --test reference_member_selection \
   --test cli_realms --test script_choice --test role_demand \
   --test role_receiver_constructors --test role_receiver_patterns --test script_operation_callbacks \
   --test script_reference_annotations --test union_roles --test script_incremental \
   --test script_modules --test script_rule --test script_bind \
   -- --test-threads=3
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
sed -n 's/^ *lake env lean --trust=0 --run \(Run[A-Za-z0-9]*\.lean\)$/\1/p' .github/workflows/lean.yml |
  (cd lean && while read -r example; do lake env lean --trust=0 --run "$example"; done)
```

## 比較の再現

この比較と solve-sharing、bound-observations、expression-sharing の記録は
統合前の計測時のコミット番号を使う。公開履歴ではその一部の親が変わった。
[展開用スクリプト](archive.sh)は計測時の基点に公開した差分を一時インデックスで適用し、
記録した Git ツリーの ID と一致した場合だけファイルを展開する。
計測値は当時のままで、履歴の参照方法だけを更新した。

リポジトリのルートで実行する。下記では両版を独立に展開する。
計数用の変更が release の検査器へ入らないように、両方の release を先に作る。

```bash
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
K=notes/verification/2026-12-31-single-list-table
L=notes/verification/2026-12-31-operator-sharing
V=notes/verification/2026-12-31-probe-sharing
W=notes/verification/2026-12-31-syntax-walk
control=750b3388c61054432baece4743c92b7dd6e639c7
final=e6a1d4eda099c006338ed9b24d6867d02166751a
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
python3 -B "$W/inputs.py" "$tmp"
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
for side in control final; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  bash "$W/archive.sh" "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu "$tmp"/diffs/*.yu \
    "$tmp"/fronts/*.yu "$tmp"/extra/*.yu "$tmp"/scales/mixed0*.yu "$tmp"/order/*.yu > "$tmp/$side.all"
  "$tmp/$side" --report "$tmp"/joint/*.yu > "$tmp/$side.joint"
  "$tmp/$side" --report "$tmp"/shared/*.yu > "$tmp/$side.shared"
  "$tmp/$side" --report "$tmp"/depth/*.yu "$tmp"/probes/*.yu > "$tmp/$side.walk"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
done
cmp "$tmp/control.check" "$tmp/final.check"
for sample in all joint shared walk; do
  cmp "$tmp/control.$sample" "$tmp/final.$sample"
  python3 -B "$M/compare_reports.py" "$tmp/control.$sample" "$tmp/final.$sample"
done
for side in control final; do
  export CARGO_TARGET_DIR="$tmp/target-$side"
  dir="$tmp/source-$side"
  python3 -B "$W/work.py" "$dir"
  (cd "$dir" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
    --features syntax --example inference_work)
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" \
    "$tmp"/depth/*_{01,02,04,08,12,16,20}.yu > "$tmp/$side.csv"
done
python3 -B "$W/counts.py" "$tmp"
for side in control final; do
  printf '%s 1\n' {0..19} | timeout 200s valgrind --tool=callgrind --cache-sim=no \
    --callgrind-out-file="$tmp/$side.ir" "$tmp/$side"
  tail -n 1 "$tmp/$side.ir"
  callgrind_annotate --threshold=99.99 --auto=no "$tmp/$side.ir" > "$tmp/$side.annotate"
done
timeout 200s taskset -c 2 "$tmp/control" --pair "$tmp/final" > "$tmp/control.jsonl"
python3 -B "$M/summary.py" "$tmp/control.jsonl" --suite
python3 -B "$M/summary.py" "$tmp/control.jsonl" --suite --wall
entry='<yu_core::effect::nominal::syntax::prelude::Prelude>::check_at'
for side in control final; do
  printf '%s 1\n' 3 13 15 | timeout 40s valgrind --tool=callgrind --cache-sim=no \
    --dump-before="$entry" --dump-after="$entry" \
    --callgrind-out-file="$tmp/$side.groups" "$tmp/$side"
  grep -hE '^(desc: Trigger|totals:)' "$tmp/$side.groups".*
done
```
