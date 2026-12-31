# 推論で共有する伝播の検証

2026-12-31。基準は `1488da7690642c0ccf76c633a3df711339ca5316`。
候補はこの記録を含む変更の Rust 実装。[設計と定理の範囲](../../design/2026-12-31-propagation-sharing.md)。

## 何を数えるか

同じ選択回に重なる要求がある場合と、共有機会の少ない場合を区別する。
前者では辺を何回読むか、後者では索引を作る費用が検査全体を重くするかを見る。
辺の回数は次の固定グラフで確かめた。旧方式の欄は各要求からの独立探索または
入力数で決めた走査回数から求めた値。候補の欄は Rust のテストで検査した値。

| 入力 | 旧方式 | 共有後 | 範囲 |
| --- | ---: | ---: | --- |
| 長さ 8,192 の鎖の全接頭辞 | 33,558,528 | 8,192 | 辞書の要約に用いる先行辺 |
| 8,192 回にわたり同じ右辺を足す列の全接頭辞 | 67,117,056 | 16,384 | 署名の共有表に渡した先行辺 |
| 入力 1,024 個が一巡し、別々の出力へ流れる二列の関数群 | 20,480 | 5,120 | 個別探索と一括伝播の合計 |

鎖の第 i 番の到達範囲には i 辺、加算列には 2i 辺ある。両方とも長い方から要求した。
加算列のテストは共有表を直接使う。通常の署名読み出しでは辺のある最初の要求を
個別に処理するので、上の順なら最大 16,384 辺が別に掛かる。再帰群では最初の二回に
2,048 辺ずつ、残りの一括伝播で 1,024 辺を従来 16 回、候補 1 回調べる。
成分分解、分類、変数列の生成、各列の読み出しはこれらの計数の外にある。

## 検査

Rust では 3 頂点の有向グラフ全 512 個について、6 通りの要求順、8 通りの捕捉点、
初期の命名集合 8 通りと重複を含む演算順 3 通りをそれぞれ検査した。
別に変数列の 64 点超過、合流と循環、異なる固定変数、注釈、選択回の切り替え、
63・64・65 入力成分の交互配置を検査した。テストビルドでは共有表から得たスカラーの
変数一覧と下限を、元の個別探索とも比較する。

ルートで以下を実行した。Lean のコマンドのみ `lean/` から実行する。

```sh
export CARGO_TARGET_DIR="$T/target" CARGO_BUILD_JOBS=5
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 LEAN_NUM_THREADS=4
export RUST_MIN_STACK=16777216
YULANG_OUTPUT_REPORT="$T/newReads.lean" timeout 280s cargo test --locked -p yu-core --features syntax --lib -- \
  '::graph::prerequisites::reads::' 'recursive::branch::infer::tests' 'check_output_reads' \
  '::graph::project::scalars::' --test-threads=2
export YUAMI_CACHE=off YULANG_CACHE=off
timeout 220s cargo test --locked -p yu-core --features syntax --lib -- \
  'rows::graph::' 'script::attached::' 'recursive::branch::' --test-threads=2
timeout 300s cargo test --locked -p yu-core --features syntax \
  --test attached_impl --test role_demand --test script_float_rows --test script_methods \
  --test script_errors --test script_weak --test script_nested_columns --test script_aliases \
  --test union_roles --test union_numbers --test union_program --test union_capture --test recursive \
  -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

対象 17 件は拡大検査 368 件に含まれる。別に結合検査 13 本の 249 件が通った。
整形、依存関係、ワークスペースの検査も通った。
辞書の検証記録 362 件は Lean のカーネルで検査した。変更前の同じ検査の記録と比べると、
`WeakFields.inputs` の 2 件の訪問列で `[6, 1]` と `[1, 6]` が入れ替わった。
この列は `HashSet` の列挙から作られる。判定と入力集合は一致した。

```sh
cd lean
lake build --wfail Fresh.FlowShare Yulang.ConeWork Yulang.CarrierShare Yulang.ScalarShare
lake env lean --trust=0 -DwarningAsError=true --run RunRustOutput.lean
lake build --wfail Yulang.GroundedDispatch Yulang.PendingTuple Yulang.InitializerInputs \
  Yulang.WeakKeys Yulang.WeakTail Yulang.DefaultTuple Yulang.WeakFields
timeout 220s lake env lean --trust=0 -DwarningAsError=true "$T/newReads.lean"
set -o pipefail
{
  echo 'import Fresh.FlowShare'
  sed -n '2,/^open Fresh$/p; /^#print axioms Fresh.FlowShare\./p' Fresh/Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
{
  echo 'import Yulang.ConeWork'
  echo 'import Yulang.CarrierShare'
  echo 'import Yulang.ScalarShare'
  echo 'import Lean'
  sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{
    p
    /Axiom allowlist passed for .* from Yulang modules/q
  }' Audit.lean
  sed -n '/^#print axioms Yulang.UnifiedInference.AssociatedBounds.OutputShare.Frontier.cover$/,/^#print axioms Yulang.ScalarShare.reuse_exact$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

対象ビルド、生成コード照合、検証記録の再検査が通った。対象の公理監査は
Fresh の 32,754 宣言で `propext` と `Quot.sound`、Yulang の 10,914 宣言で
さらに `Classical.choice` を許可し、違反はなかった。
Lean 全体のビルド・監査、Rust 全機能の全テスト、実行系の計測は行っていない。

## 実例と比較の入口

Linux 6.18.58.1 (WSL2)、x86-64、Core i7-12700、rustc 1.100.1。
`yu-core` は `--release --features syntax`、[比較用の実行ファイル](probe.rs) は
`rustc -O`、mimalloc を使用。ルートで実行する。
`BASE` は基準のチェックアウト、`FIRST` は初版 `53c7fe4ec9` のチェックアウトとする。
実際の比較では変更前に基準版をビルドし、同じ作業場所に初版、最終版を順に作った。
基準版の rlib は別名で保持した。以下はビルド先を使い回す再現例。

```sh
set -eu
T=$(mktemp -d)
trap 'rm -rf -- "$T"' EXIT
export CARGO_TARGET_DIR="$T/target" CARGO_BUILD_JOBS=5
export YUAMI_CACHE=off YULANG_CACHE=off
r=notes/verification/2026-12-31-propagation
build_probe() {
  (cd "$1" && cargo build --locked --release -p yu-core --features syntax --lib)
  python3 -B "$r/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/$2"
}
build_probe "$BASE" before
build_probe "$FIRST" first
build_probe . after
for version in before after; do
  "$T/$version" --check >"$T/$version.check"
  timeout 210s "$T/$version" --sources examples/[0-9]*.yu examples/stats/*.yu >"$T/$version.sources"
done
cmp "$T/before.check" "$T/after.check"
cmp "$T/before.sources" "$T/after.sources"
timeout 300s python3 -B "$r/compare.py" --cpu 13 "$T/before" "$T/first" >"$T/first.jsonl"
timeout 240s python3 -B "$r/compare.py" --cpu 2 --repeat-small 16 \
  "$T/before" "$T/first" >"$T/grouped.jsonl"
timeout 240s taskset -c 2 "$T/before" --pair "$T/after" >"$T/final.jsonl"
python3 -B "$r/compare.py" "$T/final.jsonl"
```

- `stationarity` と `regression` は `examples/stats/` の同名のスクリプト。
  `overlap` は 256 段の条件分岐の途中結果それぞれに `Score` を要求する。
  `arithmetic` は同じ右辺を使う 256 段の加算。構築済みの標準環境とソースから
  `Prelude::check_at(..., false)` を測る。構文解析と依存の解決を含み、型の表示は含まない。
- `independent` は独立な恒等関数、`constant-cycle` は定数を返す相互再帰、
  `forward-cycle` は引数を転送する相互再帰。各 1,024 関数で、構築済みの式から
  `Program::compile` を測る。各回の計時の外で全署名と入口数 5,120 を検査する。
- 各比較で同一 CPU に固定した二つのプロセスを使い、各例を予熱 1 組、計測 3 組。
  入力順を回転させ先行する版を交替する。単位は一検査または一コンパイルのミリ秒。
  生データの `sample = 0` は予熱。`cpu_ns` は実行スレッドの CPU 時間、
  `wall_ns` は実時間。どちらも `count` 回の合計。コンパイル結果の破棄は計時の外。
  他の作業が同時に走る環境で、CPU の周波数や物理コアの専有は保証していない。

## 結果

初版の [第 1 回](first.jsonl) は CPU 13、10.372 秒。スクリプト各 1 回、関数群各 32 回を
一組の片側とした。短い例にばらつきがあったので、[第 2 回](grouped.jsonl) は CPU 2 に移し、
統計以外の一組の回数を 16 倍にした。18.074 秒。初版の第 2 回のスレッド CPU 中央値は、
重なる辞書要求で 21.1% 減、加算列で 19.8% 増、独立した関数群で 20.1% 増だった。
そこで、孤立した関数と短い署名の処理を設計 §6 のように変更し、
縮約と一括伝播を独立の関数に分離した。

[最終版](final.jsonl) は CPU 2、15.747 秒。第 2 回と同じ一組の回数で、
短い例は組ごとに 8 分割し、小分けにした単位でも先行する版を交替した。
基準版と最終版が直接通信し、最初の二比較のような別の進行役は置かなかった。
したがって初版と最終版の計測条件には差があり、各修正の効果は単独では判定できない。
計測用の起動数は 3 + 3 + 2 = 8、合計 44.193 秒。ビルドと出力照合は別。
JSON Lines の各ファイルは `python3 -B "$r/compare.py" ファイル名` で集計できる。
初版の二比較は `--pair` を追加する前の同じ検査・計測関数を使った。

以下は最終比較の中央値と最小値から最大値まで。差は各版の中央値の比から求めた。

| スレッド CPU (ms) | 基準 | 最終版 | 差 |
| --- | ---: | ---: | ---: |
| stationarity | 472.800 (260.234–524.845) | 507.494 (252.120–509.973) | +7.3% |
| regression | 484.859 (259.549–535.252) | 511.747 (245.824–566.469) | +5.5% |
| overlap | 6.732 (6.705–6.789) | 5.114 (4.975–5.228) | -24.0% |
| arithmetic | 1.849 (1.810–1.879) | 1.872 (1.745–1.917) | +1.2% |
| independent | 0.186 (0.183–0.194) | 0.200 (0.198–0.207) | +7.6% |
| constant-cycle | 0.705 (0.698–0.735) | 0.730 (0.706–0.739) | +3.6% |
| forward-cycle | 0.708 (0.700–0.725) | 0.708 (0.697–0.721) | +0.0% |

| 実時間 (ms) | 基準 | 最終版 | 差 |
| --- | ---: | ---: | ---: |
| stationarity | 472.856 (260.274–524.893) | 507.558 (259.049–510.004) | +7.3% |
| regression | 488.507 (259.824–535.329) | 511.825 (245.872–566.597) | +4.8% |
| overlap | 6.737 (6.711–6.796) | 5.122 (4.984–5.234) | -24.0% |
| arithmetic | 1.854 (1.815–1.883) | 1.877 (1.749–1.921) | +1.2% |
| independent | 0.187 (0.184–0.194) | 0.201 (0.199–0.208) | +7.6% |
| constant-cycle | 0.722 (0.699–0.782) | 0.731 (0.708–0.740) | +1.3% |
| forward-cycle | 0.726 (0.702–0.750) | 0.709 (0.698–0.722) | -2.4% |

重なる辞書要求は全 3 組で 22.0–26.1% 短縮した。独立した関数群は全 3 組で
7.0–8.0% 遅く、短い経路を直接処理しても退行が残った。ここは一括伝播に進まないので、
出力列の共有そのものの費用と断定できない。定数の相互再帰も全組で 0.5–3.6% 増えた。
加算列、転送を伴う再帰では明瞭な改善は見られない。統計 2 例では最終版の中央値は増えたが、
組ごとの差の符号が変わり範囲も広い。これらの計測から一般の型検査全体の高速化は主張できない。

通常の例 23 本と統計の例 72 本の検査は両版で成功し、警告と報告された型が一致した。
追加 3 例では診断が一致した。`pair` の表示は両版とも `61..74` の
`Unsupported(FieldTail)` のままである。加算列と辞書の例で公開された型はそれぞれ
`'a -> 'a -> 'a where 'a: Add`、`bool -> array int` だった。
