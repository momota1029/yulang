# 十進整数 2 列の読み取りと集計

[30 万行の集計プログラム](../../../../examples/16_grouped_file.yu)を変えずに、起動後の実経過時間の中央値が
77.18 ms から **13.15 ms** に短縮した。同じ計測内の新旧比は実経過時間で **5.87 倍**、CPU 時間で **4.80 倍**。
この入力では Polars と R data.table より両方の時間が短かった。Rust と Yulang の測定範囲は重なり、
CPU 時間の中央値の差も 0.1 ms 未満なので、両者の優劣は判定できない。

## 同一ファイルの読み直しから整形まで

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 77.18（72.04–95.08） | 63.19（56.96–66.31） |
| Yulang 変更後 | 13.15（13.01–15.33） | 13.15（13.01–13.16） |
| Rust | 13.88（13.63–15.80） | 13.07（12.95–13.64） |
| Polars | 37.31（30.64–48.30） | 28.31（26.17–29.24） |
| DuckDB | 101.26（92.88–113.77） | 95.84（85.60–97.30） |
| R data.table | 53.00（42.00–67.00） | 36.00（35.00–43.00） |
| Julia | 86.48（70.62–99.23） | 83.49（69.19–85.43） |

[実測値](decimal.jsonl)のうち、各処理系の予熱 1 回を除く 3 回の中央値（最小–最大）。
速度比は丸める前の中央値を使った。各処理系を順に起動し、処理系ごとに 4 回連続して同じ入力を処理した。
ファイルの読み直し、条件による絞り込み、キーごとの件数と合計の計算、キー順への整列、
全出力をメモリ上に整形するところまでを含む。初期化、ソースのコンパイル、検算は計時の外。

入力は見出しと引用符のない十進整数 2 列、2,633,403 バイト。右列が 5,000 以上の行は 149,704 件、
その合計は 1,121,763,389。予熱を含む 28 回すべてで 1,000 グループと全体の出力が独立に求めた期待値と一致した。
入力と期待値のハッシュも[前回の記録](resident.jsonl)に一致する。

前回の起動後の Yulang は 44.21 ms だったが、今回の比較元は 77.18 ms。
共用マシンでの並行作業や、前回の測定以降の別の変更があり、条件は揃っていない。
今回の実経過時間には CPU 時間との差が大きい試行もある。比較は表の中の同じ入力と各実装に限る。
一般の CSV 処理や他の入力サイズでの速度は未検証。

## 起動から終了まで

起動後の予熱 1 回の実経過時間が変更前 77.08 ms、変更後 121.78 ms だったため、
単発の実行にも影響が出るか、新旧の Yulang だけを[毎回新しいプロセスで比較した](decimal-cli.jsonl)。
予熱 1 組に続く 3 組は、新旧、旧新、新旧の順で実行した。OS のファイルキャッシュは消去していない。
標準出力は一時ファイルに書き出し、全 8 回で起動後の比較と同じ期待値に一致した。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) | ユーザー時間 (ms) | システム時間 (ms) |
| --- | ---: | ---: | ---: | ---: |
| Yulang 変更前 | 87.67（83.34–89.23） | 86.75（83.01–88.65） | 63.25（56.42–67.03） | 19.77（19.71–32.24） |
| Yulang 変更後 | 84.37（57.13–107.40） | 84.06（56.70–105.55） | 32.02（30.24–43.00） | 52.03（26.46–62.55） |

ユーザー時間は短くなったが、システム時間の振れが大きく、プロセス全体の実経過時間の差は判定できない。
予熱時の遅延の原因も特定していない。最大常駐メモリは全試行で同じ値を返し、
前回と同様に親プロセスの影響を切り分けていないため比較に使わない。

## 変更した処理

[前回](README.md)の実行器は 1 ブロックごとにコールバックの命令を調べた後、
区切りの探索、余白の除去、整数への変換、条件分岐、加算と表の更新を各行で解釈していた。
前回のバイナリで起動から調べた `perf record -e cpu-clock:u -F 8000` の 724 サンプルのうち、
261 が `Plan::step`、45 が `partition`、30 が `decimal_word`、23 が `Lines::row`、20 が `trim` に入った。
これは最適化箇所を選ぶための単発のサンプルで、関数ごとの正確な所要時間は測っていない。

- [行の走査](../../../../crates/yu-core/src/recursive/branch/vm/lists/lines.rs)では、
  1 バイトの区切り文字と LF または CRLF を確認しながら、2 列の符号なし十進数字を読み取る。
  各列は 1–20 桁で、各桁の演算が符号付き 64 ビットに収まる場合だけ採用する。
  結合した先頭行があるときは、その行の末尾に対応する元のブロックの位置を使い、同じ行を二度読まない。
  最後の未完の断片は従来どおり処理する。
- [命令の選択](../../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines/aggregate/select.rs)は、
  既存の検査を通った命令列から各列の位置と比較対象の整数を取り出す。
  分岐ごとに 2 列の値域を分割して、成功する範囲ごとに累積値および表の各成分に足す列か定数を決める。
  読み出した要素と書き込み先が一致しないときや、検査すべき加算が残るときは通常の命令列を使う。
- [集計の実行](../../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines/aggregate.rs)は
  元の行順を維持する。リストと対象の組の両方を単独で所有する場合だけ、同じ場所で読み出して更新する。
  すべての加算が成功するまで書き込まない。共有、桁あふれ、対象外の入力では確定済みの行数をもとに
  その行から従来の `Plan::step` を続ける。必要なら同じ行で汎用の `Step` に戻る。
  条件から外れた行でも、先に検査すべきキーのエラーを飛ばさない。
- 1 ブロックの解析は従来の上限 160 命令の範囲内。各行は成功範囲を順に調べるので、
  分岐数が多いプログラムではその数に比例する。途中で通常の処理に戻る場合は、
  完了した行の境界までを再走査する。加算や状態の更新は繰り返さない。
  固定したコールバックと表のサイズに対し、全体の計算量は引き続き入力長に対して線形。

[分割読込みの仕様](../../../../spec/08-errors-std.md)、
[LineWalk.applyBlock_eq](../../../../lean/Yulang/LineWalk.lean) と
[FieldBoundary.separator_eq](../../../../lean/Yulang/FieldBoundary.lean) が行と区切りの扱いに対応する。
[RegisterCalls.reduce_checked](../../../../lean/Yulang/RegisterCalls.lean) と
[RegisterLoops.resume](../../../../lean/Yulang/RegisterLoops.lean) の前提に沿って、
成功した行だけを確定する。Rust の分岐の変換やオーバーフロー検査とこれらの前提との対応は未証明。
Lean の変更や公理監査は行っていない。

## 再現手順

2026-12-26。WSL2 Linux 6.18.58.1、Core i7-12700 の論理 CPU 8 に固定した共用環境。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、DuckDB 2.0.1、R 4.5.2、data.table 1.17.0、Julia 1.13.5。
Yulang は release、syntax と mimalloc を有効化し、JIT は無効、`YULANG_CACHE=off`。
他言語側も [前回の条件](README.md#比較する仕事)と同じく 1 スレッドに設定した。

比較元は `69cda56664`。並行開発による差を除くため、比較先は同じ版に今回の実行器の差分だけを適用したもの。
この版の作業ツリーを二つ用意し、変更後に使うツリーの場所を `candidate` に指定する。
記録のある版のリポジトリルートで次を実行する。

```sh
src=crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines/aggregate.rs
impl=$(git log -1 --format=%H --diff-filter=A -- "$src")
git diff "$impl~3" "$impl" -- crates/yu-core | git -C "$candidate" apply
```

各ツリーで別々の `CARGO_TARGET_DIR` を設定してビルドする。

```sh
cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
cargo build --release --locked -p yu-syntax --lib
```

`before` と `after` は各ビルド先の `release/yulang` へのパス。
比較用の Python は Polars と DuckDB が入った環境を使う。
記録のある版のリポジトリルートで次を実行する。

```sh
d=notes/verification/register-throughput/groups
python3 -B "$d/compare.py" "$before" "$after" --cpu 8 --rows 300000 --pairs 3 --resident > decimal.jsonl
python3 -B "$d/compare.py" "$before" "$after" --cpu 8 --rows 300000 --pairs 3 --only before after > decimal-cli.jsonl
python3 -B "$d/verify.py" "$before" "$after"
python3 -B "$d/../verify.py" "$before" "$after"
```

[比較スクリプト](compare.py)の起動後の比較は親 1 プロセスと各処理系の 7 プロセス、合計 8 プロセスで 29 秒。
この秒数には入力生成と比較用プログラムのビルドを含む。ビルド自体は計測プロセスの数に含めていない。
これに先立ち、前回測定時の変更後の実行ファイルを使って CPU サンプルを採取した。
同じ入力を `input.csv` とすると、コマンドは次のとおり。

```sh
YULANG_CACHE=off perf record -o initial.data -e cpu-clock:u -F 8000 -- taskset -c 8 "$previous" run examples/16_grouped_file.yu -- input.csv
perf report -i initial.data --stdio --no-children -n
```

プロファイルは `perf` の記録と集計、`taskset` から起動した Yulang で 3 プロセス、約 1 秒。
単発の実行の追加比較は親 1 プロセスと新旧 8 プロセスで約 1 秒。合計 20 プロセス、約 31 秒。
処理系ごとの分離、プロファイル、初回の遅延を調べる追加比較のため、
依頼者が許可した拡大枠を利用した。計時外のビルドと回帰検査は含めない。

## 検証

- [ファイルの境界検査](verify.py)は 49 件。元のプログラムで 33 件、変更を加えたプログラムで 16 件。
  新旧とも標準出力、標準エラー、終了コードが期待値と一致した。
  途中の符号付き整数や桁あふれ、列の入れ替え、比較の向き、最大整数との比較、
  しきい値未満でキー範囲外の行、同一キーへの 2 回の書き込みを含む。
- [既存の差分検査](../verify.py)で固定 610 件と現行 60 件の型検査、現行 60 件の実行結果が一致。
  固定集合は成功 317 件と両方で同じ診断を返した 293 件。
- 計測した版で対象の単体テスト 13 件と統合テスト 644 件、Wasm 向けの検査と Core CI の 3 コマンドが成功。
  公開時に並行開発分を取り込み、実行器と検査スクリプトの差分の一致を確認し、単体テストと Core CI を再実行した。
  全テストと JIT 専用の検査は行っていない。

```sh
cargo test --locked -p yu-core --features syntax --lib -- machine::lines lists::lines::tests fields::tests --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps --test script_file --test script_file_at --test script_file_chunks --test script_text --no-fail-fast -- --test-threads=2
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```
