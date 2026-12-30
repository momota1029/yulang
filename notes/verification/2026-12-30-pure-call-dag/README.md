# 検査専用の入口と純粋な呼出しの共有（2026-12-30）

[設計と適用範囲](../../design/2026-12-22-inference-cost.md)。
調べる単位は、型の制約を解いた後、呼出しのたびに入る関数本体である。
検査時に引数の位置だけで表せる関数を共有すると、同じ配置の本体を
繰り返し展開する費用を省ける。一方、初回には配置の照合と表の作成が増える。
この差が CLI の起動を含めても見えるかを調べた。

## 展開回数

[入力](d10.yu) は、恒等関数 `f0` の上に直前の関数を二度適用する定義を重ねる。
段数を 3 ずつ増やすと、通常の展開回数に 1 を足した数は 8 倍になる。
共有する場合は新しい定義が 3 個増える。出力の幅は変わらない。
[Lean の Forwarding.twice_exact](../../../lean/Yulang/PureCallDAG.lean) が
この列について与える展開回数と、[Rust のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/apply/dag/tests.rs)
で数えた検査時の展開と再利用を比較した。`say` など周囲の呼出しは含めない。
型注釈の有無の両方で同じ件数になる。

| 段数 k | 通常の展開 2^(k+1) − 1 | 共有時の展開 | 再利用 |
| ---: | ---: | ---: | ---: |
| 4 | 31 | 5 | 4 |
| 7 | 255 | 8 | 7 |
| 10 | 2,047 | 11 | 10 |

深さ 50 まで同じ定義を追加した入力は変更後の `check` で成功した。
この入力では変更前の検査も実行用のコンパイルも行っていない。
一般の推論、再帰、作用のある本体、実行時の計算量はこの比較の対象外である。

## CLI の比較

Linux x86_64、Intel Core i7-12700、rustc 1.100.1。
`72a4fc1341` とその上の変更をともに dev でビルドした。デバッグ情報を省き、
型情報の埋め込みを無効にして、両方に同じ `syntax,pdf` を選んだ。
ビルドごとに実行ファイルを別の場所に保存する。

```sh
unset YUAMI_STANDARD_HEADERS
export CARGO_TARGET_DIR="$(mktemp -d)"
export CARGO_PROFILE_DEV_DEBUG=0
cargo build --locked -p yu-core --features syntax,pdf --bin yuami
```

リポジトリのルートから実行する。`before` と `after` は保存したファイルへのパスである。

```sh
v=notes/verification/2026-12-30-pure-call-dag
taskset -c 5 python3 "$v/compare.py" "$before" "$after"
python3 "$v/equivalence.py" "$before" "$after"
```

[比較用スクリプト](compare.py) は毎回 `YUAMI_CACHE=off` で別のプロセスを起動し、
`check` の成功と標準出力・標準エラー出力が空であることを照合する。
準備の一組を除き、順番を入れ替えて三組を集計した。
[全記録](paired.tsv) はマイクロ秒単位。準備を含む 8 回で経過時間の合計は 1.37 秒。

| 10 段、単位 ms | 変更前の中央値（最小–最大） | 変更後の中央値（最小–最大） |
| --- | ---: | ---: |
| 経過時間 | 279.210（258.741–447.247） | 38.910（37.264–45.035） |
| 子プロセスの CPU 時間 | 278.171（258.017–434.102） | 38.366（36.568–43.878） |

この例で経過時間の中央値は約 86% 減少した。並行ビルドのある環境で、
特に変更前の値にはばらつきがある。検査専用の入口と呼出しの共有の効果を
合わせた比較であり、それぞれの寄与は分けていない。release、統計や組版の
所要時間、共有できる呼出しが少ない場合の追加費用は測っていない。

## 動作の照合

[照合用スクリプト](equivalence.py) は 11 入力について `check`、
`check --types` の各終了コードと両出力のバイト列を比較する。
二重呼出し、統計と組版を併用する原稿、待ち行列、定常性、PCAtools、
子ファイルを含む組版例 2 件、警告 1 件とエラー 3 件を使う。
時間は測定しない。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- apply::dag:: --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf --test script_order --test script_apply --test script_weak --test cli_input
cd lean
lake build --wfail Yulang.PureCallDAG
{
  echo 'import Yulang.PureCallDAG'
  grep '^#print axioms Yulang.PureCallDAG\.' Audit.lean
} | lake env lean --trust=0 --stdin
```

追加した 7 件の公理検査で確認した依存は `propext`、`Classical.choice`、
`Quot.sound` の範囲内である。対象は参照先が確定した核で、Rust の抽出処理や
ソース全体との対応は未証明である。

同梱ライブラリを検査した dev 版も作成した。リポジトリのルートから
同じプロファイル設定で次を実行する。

```sh
export YUAMI_BUILD_PROFILE=dev
export YUAMI_STANDARD_HEADERS="$(mktemp -d)/checked.bin"
bash scripts/release/build-checked.sh
python3 "$v/equivalence.py" "$before" "$CARGO_TARGET_DIR/debug/yuami"
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  --ignored prechecked_distribution_reads_real_clients_from_an_empty_cache --test-threads=1
```

28 通りの情報を生成し、空のキャッシュからの再利用テストが通った。
このテストは同梱情報を読み込んだことも確認する。
CLI の出力照合だけでは、個々の入力で再利用が起きたことまでは分からない。

埋め込みの有無のそれぞれで、変更前と 22 件すべての終了コードと両出力が一致した。
