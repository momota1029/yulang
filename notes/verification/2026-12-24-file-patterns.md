# 例題「最も遅いリクエスト」の行照合

2026-12-24 JST。対象は [slowest.yu](../../examples/config-file-text/slowest.yu)
を実行する CLI 1 回である。入力の生成は除き、プロセスの起動、コンパイル、
ファイルの読み出し、照合、集計、出力を含めた。

## 変更と判断

[§9 の認識器](../../crates/yu-core/src/recursive/branch/recognizer.rs)では、
トークンの両端を調べるたびに必要なところまで元入力の書記素境界を列挙する。
ASCII の隣り合う 2 バイトが CR LF 以外なら、その間は境界と確定できる。
ここで既存の `plain_edge` を使うと、該当する位置の検査は定数時間になり、
一度も索引を必要としない行には索引の割り当ても発生しない。
他の位置では従来の索引を使う。全体としてこの例の処理量は入力長に比例する。

捕捉は 4 個までをインラインに保持し、入れ子の規則では末尾の位置だけを返す。
小さな照合ごとに分岐や固定サイズの領域が増えるため、
通常の行集計において既存の実装と比べて十分な効果があるかを調べた。
以下の結果からこの組み合わせを採用した。変更ごとの寄与は切り分けていない。

## 入力と手順

Linux x86_64、Intel Core i7-12700、rustc 1.100.1。
A は `7f7d7ef728`、B はこの変更を加えた作業版。
ともに後続の `8224c7740d` を取り込む前に、
`cargo build --locked --release -p yu-core --features syntax --bin yulang` で作成した。
両方とも B 側の同じ原稿、入力ファイル、作業ディレクトリから実行した。
入力は 13,000,000 バイト、400,000 行。次の内容で生成した。

```python
from pathlib import Path
row = Path('examples/config-file-text/access.txt').read_bytes().rstrip(b'\n') + b'\n'
row += b'GET /api/service_inventory_snapshot_2026 took 132 ms\r\nGET /api/billing_account_summary took 12 ms\n'
Path('../out/log.txt').write_bytes(row * 50000)
```

Python の親プロセスを `os.sched_setaffinity(0, {16})` で固定した。
論理 CPU は直前 0.4 秒の `/proc/stat` からアイドル時間の増分が最大のものを選んだ。
次の処理を予熱 A B の後に B A、A B、B A の順で行った。
各回とも終了コードと標準出力の全バイトが一致した。

```python
import os, resource, subprocess, time
os.environ['YULANG_CACHE'] = 'off'
def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime

def sample(binary):
    before = cpu()
    start = time.perf_counter()
    result = subprocess.run([binary, 'run', 'examples/config-file-text/slowest.yu',
                             '--', '../out/log.txt'],
                            stdout=subprocess.PIPE, check=True, timeout=60)
    wall = time.perf_counter() - start
    used = cpu() - before
    assert result.stdout == b'../out/log.txt  requests=250000 total=13200000ms peak=132ms /api/service_inventory_snapshot_2026\n'
    return wall, used
```

## 結果

単位は秒。3 回の中央値と最小値–最大値を示す。

| 対象 | A | B |
| --- | ---: | ---: |
| 経過時間 | 1.4572（1.4211–1.6598） | 0.8945（0.8686–1.0963） |
| ユーザー時間とシステム時間の和 | 1.4496（1.4108–1.5985） | 0.8917（0.8635–1.0588） |

予熱を含めて子プロセス 8 回、計測ループの経過時間は 9.93 秒。
この入力では経過時間の中央値が約 39% 短くなった（A / B は 1.63）。
他の言語、異なる入力長、Unicode 中心のデータ、メモリの最大使用量、Wasm は比較していない。

## 意味の検査

- `cargo test --locked -p yu-core --features syntax --test script_rule --test script_file_chunks -- --test-threads=2`
  で規則と分割読み出しを検査した。入れ子の規則、5 個の捕捉、結合文字の途中の不一致を含む。
- 同じパッケージと機能で `--test script_text`、`--test cps_runtime patterns::`、
  `--test cli_cps host::` を検査した。CLI の例には 64 KiB 境界をまたぐ文字、
  CRLF、終端の改行なし、空ファイル、同じ最大値、複数ファイルを含めた。
- [Fresh.Rule](../../lean/Fresh/Rule.lean) の `Item.tokenAt_fast` は、
  局所検査が真なら元入力の境界であるという前提の下でトークン照合を保存する。
  `seqRest_eq` と `firstRest_eq` は、内側の捕捉を捨てても
  最初に成功する選択肢が残す接尾辞が等しいことを述べる。
  Unicode の分割器の実装や Rust と核の対応は証明対象に含まない。

`8224c7740d` の上でも `script_rule`、`script_text`、`cps_runtime patterns::`、
`cli_cps host::` と `--test script_file_chunks -- --skip bioc_files:: --test-threads=2`
を実行した。時間比較は繰り返していない。
