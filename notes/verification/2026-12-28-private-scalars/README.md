# スカラー初期化式の型推論とリンク

2026-12-28。前回の[レジスタ複製の削減](../2026-12-28-vm-slots/)後に原稿処理などが変わったため、
`cded11b063` を基準に `4175b5eb34` と比較した。
[格子路](../../../examples/yumark_paths/main.yu)（3,890 バイト）と
[花とグラフ](../../../examples/yumark_graphics/main.yu)（3,240 バイト）では、
初期化式の準備とリンクを合わせて実行命令数がそれぞれ **50.67%、48.47% 減った**。
両方とも実行用イメージ、PDF、HTML が新旧でバイト単位で一致した。

## 命令数とグラフの大きさ

[測定値](profile.jsonl)の Ir は Callgrind で各版・各原稿を 1 回ずつ処理して得た。
呼び出し先を含む。準備とリンクは別の呼び出しで、どちらもコンパイル本体に含まれる。

| 処理 | 格子路（旧 → 新） | 花とグラフ（旧 → 新） |
| --- | ---: | ---: |
| `Program::prepare_slots` | 130,168,963 → 69,069,660（−46.94%） | 102,682,069 → 56,848,913（−44.64%） |
| `Solved::link` | 70,727,215 → 30,035,632（−57.53%） | 55,858,560 → 24,843,399（−55.52%） |
| 上の 2 件の合計 | 200,896,178 → 99,105,292 | 158,540,629 → 81,692,312 |
| `Prelude::compile_body` | 1,335,449,513 → 1,234,262,955（−7.58%） | 1,225,739,346 → 1,149,753,992（−6.20%） |
| PDF 作成プロセス全体 | 1,757,268,148 → 1,658,672,295（−5.61%） | 1,518,687,502 → 1,443,198,312（−4.97%） |

旧版の格子路では `shape::resolve_scoped` が 17,113,566 命令、`Fixed::lower` が 15,488,306 命令、
`Frame::emit` が 39,885,778 命令を使った。どちらの原稿も公開部分はリテラル 1 個で、
初期化式の実行時の関数呼び出しは 0 件だった。
[開発用ビルドでの計数](image.py)では、数値演算の精度を解決する直前の点数と演算数を調べた。

| 項目 | 格子路（旧 → 新） | 花とグラフ（旧 → 新） |
| --- | ---: | ---: |
| 初期化式 | 98,018 → 98,018 | 81,163 → 81,163 |
| 型の制約グラフの点数 | 109,916 → 3,645（−96.68%） | 74,883 → 7,448（−90.05%） |
| 精度の決定を保留した演算 | 11,396 → 220 | 13,333 → 2,138 |
| イメージを JSON にしたバイト数 | 12,523,398 → 12,523,398 | 10,292,331 → 10,292,331 |

## 適用条件と検証の境界

[入口](../../../crates/yu-core/src/recursive/branch/compile.rs)では既存の `independent` を先に調べる。
公開関数がリテラルを返す 1 個だけで、初期化式が先行位置だけを読むスクリプトを扱う。
関数呼び出し、名目型、空でない範囲の参照、増分コンパイルや役割の制約などがあるときは
従来の経路で検査する。定義を間引いたり、別のコンパイルの解を持ち越したりしない。

- [命令生成](../../../crates/yu-core/src/recursive/branch/compile/direct.rs)で、
  型が確定した結果には実行時のタグの集合を直接持たせる。値の計算と効果を命令列に残す。
  未確定の合流や演算、位置間の制約と明示的な停止には必要な点を作る。
  読み取り結果に別の値が流れ込む場合、元の位置と分けてその結果を受ける。
- 分岐では、どの条件が実行時に成立するかにかかわらず全ての枝を検査する。
  同じ選択式の結果を一つの合流点に送る。後続の命令を省く処理は制約を解いた後に行う。
  停止そのものが持つ空の上限は、停止の結果を読む別の位置には課さない。
- [精度の決定](../../../crates/yu-core/src/recursive/branch/infer/precision.rs)は
  通常経路と共通で、保留した演算を一つの列で渡す。外に出す引数の上限がないので、
  下限の伝播後に各位置の要求を検査できる。逆向きの辺は作らない。
- [リンク](../../../crates/yu-core/src/recursive/branch/specialize.rs)では
  呼び出し用の表が空であることを使い、推論済みの結果から直接エントリを作る。
  最終的な読み取り順の検査と、外部イメージを読み込む際の検証は残る。

式の節点数を N、初期化式の数を B、残る制約の点と辺を V、E、保留した演算数を P とする。
適用判定と命令生成は O(N)、グラフ構築と伝播はタグ数と精度段階が定数のもとで O(V + E + P)。
出力以外に O(B + V + E + P) と式の深さ、未処理のジャンプに応じた領域を使う。
演算やリンクが密な場合には今回の原稿ほどグラフが縮まない可能性がある。

[ClosedInitializers](../../../lean/Yulang/ClosedInitializers.lean) の `heads_cover` は、
すべての種と伝播先を覆うスカラーの集合の外では最小の解にタグがないことを示す。
`flat_join` は、枝の和集合が結果に含まれる条件を各枝と最後の候補からの包含に分ける。
両補題は公理に依存しない。Rust の全命令が仮定を満たすことや、コンパイラ全体の正しさは範囲外である。

## コンパイル時間とメモリ

[計時](bench.py)は `math_pdf --timings --flow` の `compile` 区間。
標準環境の準備、実行、組版、PDF への書き出しは含まない。
[各試行の時間](times.jsonl)は ns。各原稿で 1 組予熱後、順番を交互にして 6 組を測った。
表は中央値（最小–最大）と中央値の差の割合。各回の PDF を計時外で旧版と照合した。

| 原稿 | 旧版 (ms) | 新版 (ms) | 変化 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 格子路 | 315.835（255.241–367.223） | 283.694（261.390–407.722） | −10.18% | 4/6 |
| 花とグラフ | 293.349（255.966–383.788） | 266.248（228.528–354.257） | −9.24% | 6/6 |

格子路は 2 組で長くなった。計時時には当作業のビルドを止めたが、共有環境の負荷は変動する。
実時間の短縮率はこの標本に限る。PDF 作成全体の実時間や増分コンパイルの速度は比較していない。

[確保の計数](../2026-12-27-inference-storage/count.rs)は別の release 実行ファイルで
各 1 回。`compile_with_math_literals` の区間を測る。単位はバイト。
累計には再確保の新たな要求も含む。ピークは開始時に比べて増えた生存バイト数の最大値。
プロセス全体の最大 RSS は未計測。

| 項目 | 格子路（旧 → 新） | 花とグラフ（旧 → 新） |
| --- | ---: | ---: |
| 累計要求量 | 268,188,341 → 234,839,635（−12.43%） | 243,914,572 → 216,490,218（−11.24%） |
| ピーク | 67,836,516 → 55,656,547（−17.95%） | 60,595,632 → 48,535,622（−19.90%） |
| 確保回数 | 1,466,910 → 1,439,443 | 1,343,134 → 1,324,315 |
| 再確保回数 | 55,611 → 54,799 | 52,965 → 52,268 |

## 再現とテスト

WSL2、Linux x86_64、Core i7-12700、Rust 1.100.1、Python 3.14.4、mimalloc、Valgrind 3.26.0。
命令数は論理 CPU 12、計時と確保の計数は CPU 8。Bash、GNU time、TeX Live の書体を使う。
`valgrind` と `callgrind_annotate` が PATH にある状態で、ルートから
`bash notes/verification/2026-12-28-private-scalars/measure.sh` を実行する。
[再現手順](measure.sh)は空のビルド先を版ごとに分けている。実測時は release の依存物を共有し、
新版の前に `cargo clean --release -p yu-core --offline` を実行した。
[集計](profile.py)ではイメージの照合用に長さと SHA-256 も残す。照合自体には `cmp` を使用した。

実測では、型の事前判定と呼び出し表を省く効果が新しい命令生成の費用を上回るかを調べた。
原稿ごとの制約の密度、計数処理による計時への影響、実行順による変動を分けるため、
ユーザーの了承を得た拡張範囲で上限を 60 起動、計測 600 秒とした。
内訳は予備調査 2、確保の計数 4、Callgrind 4、イメージ検査 4、計時 28 と親 1 で 43 起動、計 116.83 秒。
出力照合だけの 8 起動を含めて 51 起動。ビルドやテストの時間を除く。

[回帰テスト](../../../crates/yu-core/src/recursive/branch/compile/direct/tests.rs)では、
完全なグラフを作る経路と突き合わせた。7 種類の入力を左右に取り、7 演算と 4 通りのリンクを
組み合わせた 1,372 通りのほか、停止と入れ子の選択式、空の選択式、効果の命令を検査した。
成功時は公開シグネチャとイメージ全体の一致、再リンクの成功を調べた。
失敗時は非公開位置を公開位置 0 にまとめたときのエラーを比較した。

次のコマンドで単体テスト 185 件（先に実行した 8 件と 4 件を含む）、結合テスト 511 件が成功。
計測用 `paired_edits` は既定で除外。全 workspace のテスト、Lean 全体のビルドと公理監査は未実施。
`tex_symbols::letter` と `math_pdf` に既存の未使用コードの警告がある。

```bash
set -eu -o pipefail
ulimit -s 65536
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=3 YULANG_CACHE=off
flags=(--locked --offline -p yu-core --features syntax,pdf)
for group in compile::fixed:: compile::direct:: ''; do
    cargo test "${flags[@]}" --lib "recursive::branch::$group" -- --test-threads=2
done
groups=(script_aliases script_casts script_modules script_handlers script_weak script_lists
        script_choice recursive recursive_case script_text script_incremental script_blocks)
spec=()
for group in "${groups[@]}"; do spec+=(--test "$group"); done
timeout 360 cargo test "${flags[@]}" -j 2 "${spec[@]}" -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --offline --workspace
cargo check --locked --offline --no-default-features -p yu-core
(
    cd lean
    LEAN_NUM_THREADS=2 lake build --wfail Yulang.ClosedInitializers
    { echo 'import Yulang.ClosedInitializers'; grep '^#print axioms Yulang.ClosedInitializers' Audit.lean; } |
        lake env lean --trust=0 --stdin
)
```
