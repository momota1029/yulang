# 同じ 13 入力での実行時間

[測定の方針](plan.md)と[入力の照合値](inputs.sha256)に従う。
各入力を別々のプロセスで 15 回ずつ実行し、最初の 5 回を除く。
3 周の 30 個の中央値を示す。初期化、コンパイル、ファイルの読み込みは各プログラム内の
計時区間に従う。Yuami は呼び出しと答えの表示を含み、比較先は答えを計時区間の外で表示する。
OCaml は `Unix.gettimeofday`、C と LuaJIT は `clock_gettime`、Node は `process.hrtime.bigint`、
Python は `time.perf_counter_ns`、Ruby は `Process.clock_gettime` を用いる。
各入力で同じ答えを返したことと、同じ処理を行ったことは分けて考える。

- `words` は Yuami、OCaml とも永続的な順序付き辞書を使用する。C、Node、LuaJIT、
  Python、Ruby では書き換え可能なハッシュ表を使用する。
- `state` は OCaml と Yuami で効果を扱う。提供された C に対応する項目はない。
- `nondet` は Yuami が継続を複数回再開する。他言語では通常の再帰による盤面探索を使用する。

Core i7-12700、WSL2 の CPU 8。Rust 1.100.1、GCC 15.2.0、OCaml 5.5.2、
Node 26.14.0、LuaJIT 2.1.1761786044、Python 3.14.4、Ruby 3.3.8。
GCC は `-O3 -ffp-contract=off`、OCaml は `-O3`。
[準備](prepare.sh)で比較用のソースを別のディレクトリにコピーする。
C と OCaml について手元の測定用ディレクトリとは別にビルドし直し、両方の実行ファイルの一致も確認した。

## 呼び出しとリスト走査の変更をまとめた比較

[リストの照合](../2026-12-29-list-patterns/versions.sh)の `heads` と
[先頭への追加](../2026-12-29-prepend-frames/versions.sh)の `search` を比較した。
通常版は `syntax,pdf`、JIT 版は `syntax,pdf,jit`。
[比較表](stage/table.md)、[全測定](stage/total.csv)、[各周と分布](stage/summary.csv)を添えた。
[起動確認](tools.csv)を経て、[本測定](meter.tsv)で 387 プロセス、
予熱を含めて 5,805 個の答えを照合した。

JIT 版の `tak` は 4.223 → 0.105 ms、`queens` は 21.816 → 0.263 ms。
`mandel` は 27.024 → 3.217 ms まで短縮したが、Node が 0.206 ms、
OCaml が 0.549 ms で、呼び出しを囲むループにも改善の余地がある。
通常版では `collatz` が 23.202 → 26.630 ms、`trees` が 14.871 → 15.745 ms と延びた。
`words`、`msort` と効果を使う入力でも差が大きい。
この段階での差を後続の個別実験の選択に用いる。

### 再現

`EXAMPLES` は提供された `b.c`、`b.ml` などと `yu/` を含むディレクトリ。
ソース本体は収録しない。OCaml の効果を扱うため 5 系の `ocamlopt` を使う。
必要な場合は `OCAMLOPT` に実行ファイルのパスを渡す。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-29-runtime-comparison
w=$(bash "$v/2026-12-29-prepend-frames/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$d/prepare.sh" "$EXAMPLES" "$w/languages"
(cd "$w/languages" && sha256sum -c "$d/inputs.sha256")
bash "$v/2026-12-29-column-scans/build.sh" "$w" heads search
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" heads search
cd "$w/current"
ulimit -s 65536
taskset -c 8 python3 -B "$d/run.py" --check-tools "$w/languages" "$w/tools.csv"
taskset -c 8 python3 -B "$d/run.py" "$w/languages" "$w/total.csv" "$w/heads-rlib/yuami" "$w/heads-jit/yuami" "$w/search-rlib/yuami" "$w/search-jit/yuami"
python3 -B "$d/report.py" "$w/total.csv" "$w/summary.csv"
```
