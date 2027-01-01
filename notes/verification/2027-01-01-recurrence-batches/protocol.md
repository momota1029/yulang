# 複数引数を更新する再帰の検証手順

リポジトリのルートで、リポジトリ外の新しい出力先と、異なる物理コアの
論理 CPU 番号を二つ指定する。Linux x86-64、Git、Rust、Python 3、GNU time、
taskset を使う。

```bash
bash notes/verification/2027-01-01-recurrence-batches/replay.sh /tmp/yuami-batches 2 0
```

[再現スクリプト](replay.sh)は 8cfc90b63c に実装の cps 以下の差分だけを
適用して候補を作る。第 4 引数を initial とすると内側だけをまとめた段階、final または省略で外側の和も含める。
基準と候補のそれぞれで、syntax,pdf と syntax,pdf,jit の release をビルドする。
計測時は依存ライブラリのビルドを再利用した。クリーンビルドではバイナリの
配置が異なることがある。ビルドと入力の一時ディレクトリは終了時に削除する。

## 結果の照合

- [準備と検査](check.sh)で[従来の 203 本](../2027-01-01-recursive-resume/protocol.md)
  と[今回の 12 本](inputs.py)をレジスタ形式にコンパイルする。
  深さ上限 0、1、2、8、65,536 ごとに通常実行と観測実行で出力とエラーを比較する。
  成功時は要求、再開、転送の回数と、選ばれた操作・表・設置番号の列も照合する。
  [集計と計時](run.sh)は 4 構成の比較記録全体の一致を検査し、深さ別の
  SHA-256 を記録する。CLI では従来の 163 本で診断も含めて比較する。
- 従来の継続 40 本と今回の 12 本は[観測ドライバ](../2027-01-01-linear-resume/probe.rs)
  で通常実行と観測実行の双方を独立に計算した期待値と照合する。
  [回数の集計](counts.py)で要求、再開、転送の一致を検査する。
  保存と復元の回数は観測結果として残す。
- [引数の並べ替え](../2027-01-01-helper-resume/permutations.py)の 41 本と
  [従来の変形](../2027-01-01-recursive-resume/variants.py)の 85 本では、
  いずれも前回の変更後の保存数を使う。[追加の変形](variants.py)では
  引数の並び順を変えつつ更新前の引数を参照する通常の再帰 30 本と継続を渡す
  再帰 120 本、偶奇で出口が異なる相互再帰 18 本を検査する。
  これらは深さ別の集計と計時には含めない。[論理呼び出しの照合](calls.sh)では
  今回の 12 本と変形 85 本、追加の 168 本で JIT 有効版の観測結果を比較する。
  [各行](calls.tsv)は入力名、呼び出し数、うち末尾呼び出し数。
  相互再帰 18 本は上限 0〜70 の全 71 通りでさらに比較し、[初めて成功する上限](depth.tsv)を記録する。
  [固定回数の fold](ranges.py) は内側の反復数 31、32、65、1031、初項の符号、外側の加減算、単項関数の有無、入力を渡す回数を組み合わせた 64 本を各版で Python の整数演算と照合する。

## 計時

[前回の計時手順](../2027-01-01-recursive-resume/timing.sh)と
[交互に実行するドライバ](../2026-12-31-recursive-code/measure.py)を再利用する。
読込、コンパイル、プロセス起動は計時外。VM の準備と出力への書き込みを含む。
二つの物理コアで並行し、各 CPU に両版を固定する。各入力を 4 回ごとに順を替えて
実行する。各版 16 回の予熱後に 16 回ずつ 6 組を測る。組内の中央値の中央値を
1 セッションの時間とし、3 セッションの中央値の比を速度比とする。
個別の txt の min_speedup と max_speedup はセッション別の比の範囲。
CSV は ns、集計は ms。CSV の base と jit は変更前と変更後を指す。
JIT の有無はディレクトリ名の jit と plain で区別する。

[集計](results.py)は入力ごとの速度比の幾何平均を取る。
new は新規 12 本、内訳は通常の再帰 ordinary が 5 本、効果を伴う effect が
7 本。mutual は effect のうち相互再帰の例。existing は既存の継続 40 本、
routes はその中の分岐と再帰 13 本、batch はそのうちカウンタを減らす自己再帰
4 本。linear は new と existing の 52 本、daily は日常例 16 本。
[近接する組の比較](../2027-01-01-helper-resume/pairs.py)は linear の
各入力について 18 組の速度比を見る。

## 個別の検証

```bash
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
cargo test --locked -j5 -p yu-core --features syntax,pdf,jit --lib -- cps::program:: --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-01-recurrence-batches/Series.lean)
bash notes/verification/2027-01-01-recurrence-batches/play.sh
```

[Wasm](play.sh) では wasm32-unknown-unknown、wasm-bindgen 0.2.130、Node を使う。
既存 54 本と今回の linear 52 本をレジスタ実行の入口から 2 回、Playground から
run と rerun で照合する。開発用の JIT 有効版、release の通常版と JIT 有効版の
cps_runtime、ワークスペースとデバッガの検査は
[評価器置換時の手順](../2027-01-01-unified-vm/protocol.md#テスト)による。

## 他処理系の参考値

```bash
here=notes/verification/2027-01-01-recurrence-batches
timeout 120 bash "$here/other/run.sh" /tmp/yuami-other 2 0
gcc -O3 -S "$here/other/walk.c" -o /tmp/walk-gcc.s
clang -O3 -S "$here/other/walk.c" -o /tmp/walk-clang.s
```

[OCaml](other/walk.ml) と [C](other/walk.c) は末尾再帰。
[Python](other/walk.py) と [Node](other/walk.cjs) は同じ順に二つの整数を更新する
ループ。C は各反復数をソースで指定し、計時する側を別にコンパイルする。
OCaml、Python、Node は関数に反復数を渡す。いずれも 256 件の総和を計算し、
答えの照合と出力は時間に含めない。Yuami は VM の準備と出力先への書き込みも含む。
ビルドとプロセス起動は全処理系とも除く。各 CPU で 16 回予熱後に 31 回測定し、
[全出力](other/samples.tsv)と[中央値および両端](other/results.tsv)を記録する。
OCaml は Unix.gettimeofday、ほかは単調増加時計を使う。C は両コンパイラとも
定数を返す機械語になった。時間は時計を読む費用に近いため倍率を計算しない。

最終段階では[追試](control.sh)を実施する。日常例だけを通常版で、指定した
二つの CPU に一つずつ固定して同じドライバで測る。初回の記録である
initial 以下の pairs.tsv と最終の pairs.tsv の run 列は、それぞれのディレクトリを
起点とした集計器の指定を表し、いずれも initial となる。
