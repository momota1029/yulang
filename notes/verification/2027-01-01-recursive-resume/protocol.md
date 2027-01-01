# 分岐と再帰を通る継続の照合手順

リポジトリのルートで、新しい出力先と論理 CPU 番号を二つ指定する。
Linux x86-64、Git、Rust、Python 3、GNU time、taskset を使う。

```bash
bash notes/verification/2027-01-01-recursive-resume/replay.sh /tmp/yuami-recursive-resume 2 0
```

[再現スクリプト](replay.sh)は 5be672e4e4 に 26e945b40d、8b768e6108、
61d3f73661 とテスト修正 9925765a1d の cps 以下の差分だけを
適用して候補を作る。第 4 引数に `initial` を指定すると最初の変更だけ、
`second` を指定すると最初の二つの変更を含めて比較する。基準と候補でそれぞれ syntax,pdf と syntax,pdf,jit の
release をビルドする。測定時は依存ライブラリのビルドを再利用した。
クリーンビルドではバイナリの配置が異なることがある。

- [準備と検査](check.sh)で[前回の 190 本](../2027-01-01-helper-resume/protocol.md)と
  [今回の 13 本](inputs.py)をレジスタ形式にコンパイルする。深さ上限 0、1、2、8、
  65,536 で通常実行と観測実行の出力とエラーを比較する。成功時は要求、再開、
  転送の回数と、選ばれた操作・表・設置番号の列も照合する。
- [前回の引数の並べ替え](../2027-01-01-helper-resume/permutations.py)の
  41 本は両版とも同じ保存数を期待する。[追加の変形](variants.py)は引数の順序、
  複数の整数の更新、定数の減算、倍増、整数の昇格、重複した引数、操作節の分岐を
  検査する。この 2 群は深さ別の集計と計時には含めない。
  [呼び出し数の比較](calls.sh)は新規 13 本と変形 85 本について JIT 有効版の
  観測で論理上の呼び出しと末尾呼び出しの回数を比較する。
  [各行](calls.tsv)は入力名、呼び出し数、うち末尾呼び出し数。
- [集計と計時](run.sh)は 4 構成の比較記録全体の一致を確認し、深さ別に
  SHA-256 を記録する。CLI は既存の 163 本で診断を含めて比較する。
  継続の 40 本は[観測ドライバ](../2027-01-01-linear-resume/probe.rs)で通常実行と
  観測実行の両方を独立に計算した期待値と照合する。[保存数の検査](counts.py)は
  従来のうち 26 本で観測値が同じこと、残る forward の保存数が最後の変更で
  半減すること、新規の 13 本で選ばれた経路を確認する。
- [計時の手順](timing.sh)と
  [交互に実行するドライバ](../2026-12-31-recursive-code/measure.py)を再利用する。
  読込、コンパイル、プロセス起動は計時外。VM の準備と出力への書き込みを含む。
  二つの物理コアで並行し、各 CPU に両版を固定し 4 回ごとに順を替える。16 回予熱後、16 回ずつ 6 組を測る。
  組内の中央値の中央値を 1 セッションの時間とし、3 セッションの中央値の比を速度比とする。
  個別の txt の min_speedup と max_speedup はセッション別の比の範囲。
  CSV は ns、集計は ms。CSV の base と jit は変更前と変更後を指す。
  JIT の有無はディレクトリ名の jit と plain で区別する。
- [集計](results.py)は入力ごとの速度比の幾何平均を取る。routes は新規 13 本、
  batch はその中のカウンタを減らす自己再帰 4 本、existing は既存の継続 27 本、
  direct と forwarded と twice はその内訳のうち前回と同じ 7 本、10 本、2 本。
  linear は継続 40 本の合計、daily は日常例 16 本。
  [近接した組の比較](../2027-01-01-helper-resume/pairs.py)は各 18 組での比を見る。

## 個別の検証

```bash
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
cargo test --locked -j5 -p yu-core --features syntax,pdf,jit --lib -- machine::evidence::shallow compile::consume::tests --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-01-recursive-resume/Routes.lean)
bash notes/verification/2027-01-01-recursive-resume/play.sh
```

[Wasm](play.sh) には wasm32-unknown-unknown、wasm-bindgen 0.2.130 と Node を使う。
既存 54 本と継続の 40 本をレジスタ実行の入口から 2 回、Playground から run と
rerun で照合する。開発用の JIT 有効版、release の通常版と JIT 有効版の
cps_runtime、ワークスペースとデバッガの検査は
[評価器置換時の手順](../2027-01-01-unified-vm/protocol.md#テスト)による。
