# 型区間の再伝播と既定値の検査（2026-12-30）

実装は `064b71169c` 上の `3fda86d3ad`。CLI 出力の比較元は `7807094cc5`。対象は [値ポートの制約解決](../../design/2026-12-22-inference-cost.md)
である。組み込みの検査済み情報は通常どおり使い、ディスクキャッシュを無効にした。
以下は CLI の `check` を入力ごとに別プロセスで実行したときの仕事量である。
所要時間、RSS、ビルド全体の短縮率は測定していない。

## 上限伝播

[計数用の差分](count.patch) は、実際の各伝播の直前に同じ配列と辺から従来の
全件スタックを別に走らせ、最後に上限の配列全体を比較する。添字と生の数値タグを
含めて一致を要求する。先頭の6例では 24,194 回すべて一致した。
`seeds` は初期スタックの要素数、`pops` は更新による再訪を含む取り出し回数、
`reads` はその際に読む辺の数である。初期スタックを作るためのポート走査、
正規形の検査と変更点の記録はこれらに含めない。

| 入力 | 全件の取り出し | 変更後 | 全件の辺の読取り | 変更後 | 省けたグラフ複製 / 対象 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 統計と組版の report | 175,083 | 88,777 | 113,894 | 82,146 | 69 / 243 |
| PCAtools | 92,752 | 53,887 | 78,094 | 60,245 | 62 / 227 |
| queue_lengths | 51,983 | 30,468 | 47,590 | 35,560 | 36 / 154 |
| stationarity | 264,998 | 144,080 | 221,473 | 165,110 | 136 / 548 |
| yumark_article/en | 163,085 | 82,728 | 101,599 | 73,830 | 60 / 207 |
| yumark_statistics/sunlight | 227,071 | 123,354 | 139,558 | 104,509 | 166 / 427 |
| 合計 | 974,972 | 523,294 | 702,208 | 521,400 | 529 / 1,806 |

初期スタックの総数は 678,204 から 226,526 に減った。初期の空の訪問を省くと
取り出し回数が減る。辺の読取りが減るのは二回目以降の伝播を変更点から始めるためである。
初回は依然として全ポートを走査する。すべての点が変化する場合には、変更点の記録も含め
従来より多くの仕事が生じ得る。

変更点を記録順にそのまま積んだ試作では、全件より辺を多く読む伝播が9回あった。
stationarity で同じ送り手に辺を加える場合、全件が162回、試作が945回だった。
変更点を整列して重複を除いた版では151回となった。今回の6例で全件より辺を
多く読んだ伝播は0回だった。一般の入力についての上界を示すものではない。

表末列は `solve_cut` の整列直後に従来なら複製していた回数を分母に取った。
この箇所で複製する 336,522 ポートのうち 76,116 ポート分が上限だけの保存と復元に
変わった。失敗時には通常の診断が必要なので、この場合は上限を再検査する。
試作時に `Prelude::standard().compile_with_math_literals` で同じ report を対象に
得た 92 / 271 は検査の入口が異なるため上表に加えていない。

## 下限と書込み

上の6例では短い探索だけで終わった。別に、同じ引数を32回別名に束縛して添字に
32回使い、最後の範囲書込みで文字列だと決まる `edit32.yu` を検査した。
先行点探索の訪問数は 1,187 から 269 に減り、175 点 67 辺の逆向きの隣接表と
下限表を一度構築した。この構築や文字列ビットの伝播は訪問数に含めない。
一度表ができた後、文字列の追加で同じ辺を二度送ることはない。
上限は従来と同じタイミングで次の周回に送る。下限は同じ周回内でも
次の問合せから見える。代入先を決める周回数そのものは変わらない。

## 再現

[全件数](work.tsv) は各ファイルの計数ログを [集計コード](count.py) と照合したもの。
計数用の差分は観測と比較用で、生成される通常の Rust には含めない。
次のコマンドは検証用に切り出したこの版の作業ツリーで実行する。
開発プロファイル、`syntax,pdf`、デバッグ情報なし。時間計測の反復は行わない。

```sh
set -eu
v=notes/verification/2026-12-30-inference-intervals
export CARGO_PROFILE_DEV_DEBUG=0
git apply "$v/count.patch"
trap 'git apply -R "$v/count.patch"' EXIT
cargo build --locked -p yu-core --features syntax,pdf --bin yuami
python3 "$v/count.py" "${CARGO_TARGET_DIR:-target}/debug/yuami"
```

## 結果の照合

* 計数を外した新旧の CLI を `YUAMI_CACHE=off` で起動し、終了状態、標準出力、
  標準エラーを照合した。[前回の22件](../2026-12-30-pure-call-dag/equivalence.py) と、
  上記の別名の数と書込み回数が4または32の場合の正常例および呼出しの添字を整数にした
  負例に対する `check`、`check --types`、`run` の計34件で一致した。
  正常例は `ba`、負例は `edit &s 1` の範囲に `InconsistentTypes`。
* `cargo test --locked -p yu-core --features syntax,pdf` の `--lib -- rows::graph::`、
  `script_text`、`script_lists`、`script_apply`、`script_weak`、`script_order`、
  `script_rows` の `product_defaults::` と `references::` を検査した。
  さらに `script_stats` の `bioc_affinity::apply_damping`、`bioc_dmm::empty_observation`、
  `bioc_dmm::reject_invalid`、`bioc_pca_graphics::a_panel`、`bioc_vectors::integer_lengths`、
  `stationarity::adf_compares`、`weights::discrete_median` の7件を検査した。
  合計556件が通った。上限の再開は単体テスト内で毎回全件からも計算し、生の表で比較する。
  3点の全512グラフで閉路、自己辺、追加辺、重複した変更点、空の上限を扱う。
* `lean/` で `lake build --wfail Yulang.UpperSinks Yulang.UpperDelta Yulang.LowerDelta Yulang.RustWeak`。
  `Audit.lean` の追加13項目を該当モジュールの import とともに
  `lake env lean --trust=0 -DwarningAsError=true --stdin` で検査し、
  依存は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。
  `lean/check-upper.sh` の Rust テストは既存のビルドを使うため `syntax,pdf`、
  `yu-syntax` の最適化指定なしで実行し、生成ファイル、上限、履歴、弱い表示要求、
  符号付きの公開位置の照合を通した。履歴は従来の全件順序を記録して再生する。
  差分の書込み順の一致は主張しない。Lean 全体のビルドと監査は対象外。

## 別件の再現例

次の4行は比較元でも変更後でも `check --types` が `89..117: Unsupported(MlArgument)` を返す。

```yu
use std::data::map::*
my lt (a:int) (b:int) = a < b
our bump delta = [1].fold (empty lt) \m k -> insert m k (k+delta)
say: to_list (bump 17)
```

最後の行を除くと `bump: 'a -> std::data::map::map(int, ('a | int), '[]) where ('a | int): Add`
が得られる。呼出しを残しても `k+delta` を `delta` または `delta+delta` にすると通り、
`if true: delta else: 1` にすると失敗する。引数を `(delta:int)` と書くと
元の式のまま `[(1, 18)]` を得る。この診断の原因は未確定である。
