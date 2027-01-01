# 関数を経由する再開の照合手順

リポジトリのルートから、未使用の出力先と利用できる論理 CPU 番号を二つ指定する。
Linux x86-64、Git、Rust、Python 3、GNU time、taskset が必要になる。

```bash
bash notes/verification/2027-01-01-helper-resume/replay.sh /tmp/yuami-helper 2 0
```

[再現スクリプト](replay.sh)は 5a32b6e46e に c2329e6de3 の cps 以下の差分だけを
適用して候補を作る。基準と候補でそれぞれ syntax,pdf と syntax,pdf,jit の
release をビルドする。測定時は依存ライブラリのビルドを再利用した。
再現時のクリーンビルドではバイナリの配置が異なることがある。

- [準備と検査](check.sh)は[前回の 177 本](../2027-01-01-linear-resume/protocol.md)に
  [今回の 13 本](inputs.py)を加える。各プログラムをレジスタ形式にコンパイルし、
  深さ上限 0、1、2、8、65,536 で通常実行と観測実行の出力とエラーを照合する。
  成功時には要求、再開、転送の回数と、選ばれた操作・表・設置番号の列を比較する。
- [引数の並べ替え](permutations.py)の 41 本は独立した非計時の検査である。
  捕捉した継続を含む三引数の順を変えて 3 × 10 + 4 + 1 の 35 を確認する。
  二度再開する例は (3 + 1) + (4 + 1) の 9 を期待する。両版での再開回数と
  保存回数を照合する。深さ別の集計には含めない。
- [実行と集計](run.sh)は 4 構成の比較記録全体が一致することを確認し、深さ別に
  SHA-256 を記録する。CLI は既存の 163 本で診断を含めて比較する。
  継続の 27 本は[観測ドライバ](../2027-01-01-linear-resume/probe.rs)で通常実行と
  観測実行の両方を独立に計算した期待値と照合する。
  [保存数の検査](counts.py)は関数に渡した 10 本、複数再開の 2 本、対照を区別する。
- [計時の手順](../2027-01-01-linear-resume/timing.sh)と
  [交互に実行するドライバ](../2026-12-31-recursive-code/measure.py)を再利用する。
  ソースの読込、コンパイル、プロセス起動は計時しない。VM の準備と出力への書き込みを含む。
  各 CPU に両版を固定し 4 回ごとに順を替える。16 回予熱後、16 回ずつ 6 組を測る。
  組内の中央値の中央値を 1 セッションの時間とし、3 セッションの中央値の比を速度比とする。
  個別の txt の min_speedup と max_speedup はセッション別の比の範囲。
  CSV は ns、集計は ms。CSV の base と jit は変更前と変更後を指す。
  JIT の有無はディレクトリ名の jit と plain で区別する。
- [集計](results.py)では各入力の比の幾何平均を使う。forwarded は h_ で始まる例から
  h_direct と二度使う 2 本を除いた 10 本、twice はその 2 本、direct は前回と同じ
  直接再開の 7 本、linear は継続の 27 本すべて、daily は日常例 16 本。

## 個別の検証

```bash
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
cargo test --locked -j5 -p yu-core --features syntax,pdf,jit --lib -- machine::evidence::shallow compile::consume::tests --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-01-helper-resume/Forward.lean)
bash notes/verification/2027-01-01-helper-resume/play.sh
```

[Wasm](play.sh) には wasm32-unknown-unknown、wasm-bindgen 0.2.130 と Node を使う。
既存 54 本と継続の 27 本をレジスタ実行の入口から 2 回、Playground から run と
rerun で照合する。開発用の JIT 有効版、release の通常版と JIT 有効版の
cps_runtime、ワークスペースとデバッガの検査は
[評価器置換時の手順](../2027-01-01-unified-vm/protocol.md#テスト)による。

[再検査](recheck.sh)では、同じドライバと実行ファイルを使い、
直前の検証の 14 本だけを対象とした。CPU 2 は JIT 有効版、CPU 0 は通常版を
先に測る。各入力の予熱と本計測の回数は最初と同じ。再検査の linear は 14 本、
direct はこのうち直接再開の 7 本である。

初回と再検査で大きく動いた対照について、[集計順の影響](pairs.py)も調べた。
同じセッションの同じ組に含まれる各版 16 回の中央値を先に比にし、
3 セッション × 6 組の 18 個の比の中央値と、短縮・延長の組数を求めた。
元の集計を残し、負荷の変動に対する感度をみる補助値とした。追加の計時は行っていない。
