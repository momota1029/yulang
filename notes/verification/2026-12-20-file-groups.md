# 整数 2 列を読みながら 1,000 グループを集計する

2026-12-20。[表データの計画](../plan/2026-12-20-data.md) の 100 万行の検算。
[前回](2026-12-20-file-fold.md) の分割読込みでは短い行の集計に時間が掛かった。
今回は、ファイルを毎回開く費用と行を処理する費用のどちらから減らすかを判断するため、
読込み、行の処理、数値の集計を同じ入力と実行ファイルで測った。

## 入力と検算

ヘッダーなしの ASCII で、行番号 i を 0 から始めて `i mod 1000,i mod 10000` の 2 列を
十進表記で出力し、各行を LF で終える。入力は 1,000,000 行、8,779,000 バイト。
[例 16](../../examples/16_grouped_file.yu) は第 2 列が 5,000 以上の行を選び、
第 1 列のキーごとに件数と合計を保持する。引用やヘッダーのある CSV は対象外。

1 万行の周期ごとにキー g の値は 5000 + g から 9000 + g まで 1000 刻みで 5 個残る。
[比較器](../../tools/script-time/lines.py) は各回、以下をすべて確認する。

- 最終バイト位置 8,779,000、末尾の空文字列を含めた行数 1,000,001、文字数 8,779,000。
- キー 0 から 999 を順に出力し、各キーの件数 500、合計 3,500,000 + 500g。
- 全体の件数 500,000、合計 3,749,750,000。

## 結果

基準は `72bed6b390`。変更は分割読込み `13bd8c3579`、添字更新 `181cc1a0c7`、
実行例・測定手順 `0d72a6ce29`。同じ [測定用コード](../../tools/script-time/group-timing.yu)
と例 16 をつなぎ、1 プロセスで次の 3 回、同じファイルを先頭から読んだ。
表は中央値と最小値から最大値。各区間は Yulang の時計、プロセス全体は Python の単調時計、
ピーク RSS は Linux の `wait4` による。

| 測定区間 | 変更前 | 変更後 |
| --- | ---: | ---: |
| ① `read_chunk` で末尾に達するまで (ms) | 3.95 (3.69–4.43) | 5.29 (4.13–7.77) |
| ② `fold_lines` で行数・文字数を集計 (秒) | 0.816 (0.796–0.845) | 0.507 (0.504–0.580) |
| ③ 数値の読取り、抽出、グループ集計と出力 (秒) | 5.701 (5.552–5.954) | 2.140 (2.066–2.168) |
| 起動・コンパイル・①〜③・終了の全体 (秒) | 6.579 (6.388–6.806) | 2.685 (2.680–2.709) |
| 3 回を通じたピーク RSS (KiB) | 17,476 (17,476–18,336) | 17,476 (17,476–17,476) |

②と③はそれぞれファイルを読み直す。③には 1,000 グループの初期化、入力サイズの検査、
集計結果 1,001 行の出力も含む。①には再オープン、位置指定、UTF-8 検査、文字列の生成が含まれる。
同じプロセスの②は①の後に走り、読み直し時には OS のキャッシュを利用できる。

この入力で②は約 1.61 倍、③は約 2.66 倍の処理速度になった。
①の全体が数ミリ秒なので、今回の範囲では継続の再開に使う明示的な読取り位置を維持する。
③に対する 2 つの変更の寄与は個別に測っていない。
①はファイルの再オープン以外も含む区間で、再オープン単体の時間は未測定である。ピーク RSS の中央値は同じで、
この測定から 1 億行でのメモリ上限や低速なストレージでの時間は判断できない。

## 実装と検証範囲

- [ファイルの畳み込み](../../lib/std/io/file.yu) は 64 KiB ごとに
  [完結した行と未完の断片](../../crates/yu-core/src/recursive/branch/vm/lists/lines.rs)
  を分け、完結した行には利用者の関数を直接適用する。LF のないブロックは断片を追加し、
  次に LF が現れたときに先頭の行だけを結合する。EOF では最後の断片を空でも渡す。
  行数の計算と走査は入力バイト数に対して線形で、全行の配列を作らない。
- [添字更新](../../crates/yu-core/src/recursive/branch/vm/lists/replace.rs) は
  列の中央で分けて更新対象のない側を共有する。16 要素以下の部分で値をコピーする。
  平らな葉の分割は範囲を使う。偏った連結木に初めて当たるとその部分の要素数に比例する
  整形が必要になる。中央で分割済みの木を繰り返し更新する場合、たどる深さは列長の対数に比例する。
  連続した binary64 配列を丸ごと複製する既存の更新経路は変更していない。
- [LineWalk](../../lean/Yulang/LineWalk.lean) の `applyBlock_eq` は任意の初期状態・
  未完の行・入力バイト列・純粋な状態更新関数について、行単位の更新とバイト単位の走査の一致を示す。
  `splitBlocks_eq` は任意の分割で最終結果が全文の行の左畳み込みと等しいことを示す。
  [IndexedUpdate.replace_eq](../../lean/Yulang/IndexedUpdate.lean) は任意の分割回数・
  葉の上限・列・添字・値について、分割と再結合の結果が Lean の `List.set` と等しいことを示す。
  実行時の範囲検査は更新の前に行う。公理依存は順に `propext`、`propext` と `Quot.sound`、
  `propext` と `Quot.sound`。Rust の参照共有、効果、UTF-8、資源量との対応は定理の範囲外。
- [実行検査](../../crates/yu-core/tests/script_file_chunks.rs) では公開型、継続を複数回再開する例、
  改行・UTF-8 境界、長い行、空入力、複数ブロックにまたがるグループ更新と不正な入力を調べた。
  VM では過去の列の保持と部分木の共有、読み直し、断片をまたぐ行の内容を検査した。

## 再現

WSL2 Linux、Core i7-12700 の論理 CPU 8、rustc 1.100.1、Python 3.11 以降。
各 1 回の予熱後に先に走る側を交替して 3 組、計 8 回。比較器の経過時間は 37.232 秒。
Lean のビルドが並行していたため、別の計測日の絶対時間とは直接比較しない。
実測では同じ出力先で基準を作って実行ファイルを退避し、変更後をビルドした。
別の出力先で再現する手順を示す。

```sh
set -eu
d=$(mktemp -d)
git worktree add --detach "$d/base" 72bed6b390
git worktree add --detach "$d/new" 0d72a6ce29
for rev in base new; do
    (cd "$d/$rev" && CARGO_TARGET_DIR="$d/$rev-target" CARGO_BUILD_JOBS=3 \
        cargo build --locked --release -p yu-core --features syntax --bin yulang)
done
timeout 560 python3 -B "$d/new/tools/script-time/lines.py" \
    "$d/base-target/release/yulang" "$d/new-target/release/yulang" --cpu 8 --groups
```

## 検査コマンド

Rust の単体テスト 31 件と統合テスト 26 対象 1,238 件が通った。
Lean は既定のビルド、公理監査、[CI の実行例](../../.github/workflows/lean.yml) 24 件が通った。
CLI から例 14、15、16 とアクセスログ集計を実行し、既存の行列積の残差平方和も照合した。

```sh
cargo fmt --check
cargo test --locked -p yu-core --features syntax --test script_text --test script_arrays --test script_file_at --test script_file_chunks \
    --test script_file --test script_ambient -- --test-threads=3
cargo test --locked -p yu-core --features syntax --lib -- arrays:: recursive::branch::vm::lists:: script::centers:: script::rows::library:: script::host::chunk:: --test-threads=3
cargo test --locked -p yu-core --features syntax --no-fail-fast --test script_lists --test script_list_ports --test script_list_view --test script_weak \
    --test script_rows --test script_surface --test script_casts --test script_imports \
    --test script_modules --test script_layout --test script_handlers --test script_aliases \
    --test script_apply --test union_numbers --test script_resumed_hygiene --test script_reference_annotations \
    --test index_library --test union_index --test list_builder --test list_program -- --test-threads=3
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --no-default-features
cargo build --locked -p yu-core --features syntax --bin yulang
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```
