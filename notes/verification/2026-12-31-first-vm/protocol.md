# 実行開始直後の比較条件

[結果](README.md)・[計画](plan.md)・[命令行の読み込み](icache/README.md)

## 実行環境

WSL2 Linux x86-64、Core i7-12700、Rust 1.100.1、Python 3.14.4、
Valgrind 3.26.0。1f74072ae9 の release と同じ版に実行器の変更を加えた release を
比較した。公開前に別の型推論の変更が 750b3388c6 まで入った。
各版の計時では型推論を 1f74072ae9 に固定した。
再現用のスクリプトは履歴を載せ直した後のコミットから各版の実行器の変更だけを
基準版に適用する。計測時の実行器と内容が一致することを検査した。
ディレクトリ jit は syntax,pdf,jit、plain は syntax,pdf。
各表の base、old は基準版、jit、new は変更版を指す。出力はメモリ上のバイト列。
両版に同じ mimalloc をリンクし、ディスクキャッシュを無効化した。
ほかのビルドと並行したため、異なる実験の絶対時間を直接比較しない。

## 計時

[比較スクリプト](compare.sh)から[前回の実行手順](../2026-12-31-portable-dispatch/measure.sh)
を呼び出した。論理 CPU 6 に固定し、両版を対にして 3 セッション測った。
forward と reverse で入力集合とビルドを測る順を逆にした。
各セッションで処理系を起動し直す。起動、ソースの読込み、コンパイル、
スレッドの作成と終了、出力検算は時間に含めない。
初回は新しくコンパイルしたプログラムに対する最初の実行を指す。
プロセスの初回起動時間や CLI 全体の時間を示す値ではない。

- first は[短い処理 12 本](../2026-12-31-portable-dispatch/paths.py)、
  cold は[配列と探索 26 本](../2026-12-31-ordered-stores/cases_multi.py)。
  [専用のスレッド](../2026-12-31-first-traversal/cold.rs)で毎回新しい
  プログラムを作り、初回だけを 7 組測った。各入力の検算に加え、
  別の初回で機械語を生成・再利用しなかったことも検査した。
- 両版を交互に先行させるため、2 組目以降の先行側は直前にも同じ処理系で
  同じ入力を実行している。入力が切り替わる最初の 1 組を除き、
  [先行順ごと](balance.py)に 3 組ずつの両版の中央値から速度比を出した。
  両順の幾何平均をセッションの値とした。表は 3 セッションの中央値と
  最小・最大。時間の中央値と速度比の中央値は別々に集計した。
  first と cold は従来の 7 組の表も残し、補正後の表の名前に balanced を付けた。
- [main](main.py) は 12 本に init と shared を加え、前回の[予熱用の実行器](../2026-12-30-map-and-text/driver.rs)
  で、同じメインスレッド上で毎回コンパイルし直し、1 回実行してプログラムを破棄した。
  初回と同じ順序補正をした。forward でだけ実施した。
- paths と warm は first と cold とそれぞれ同じ入力。daily は日常例 16 本。
  毎回新しい VM を作り、プログラムは共有した。16 回の予熱後、16 回ずつ 6 組。
  方式と入力は[前回の条件](../2026-12-31-portable-dispatch/protocol.md)を引き継いだ。
  時間は ms。初回の表の単位は µs。
- [集計](summary.py)の geomean は各集合内の速度比の幾何平均。
  集合間に共通の入力があるため、全体を 1 つの数値にはまとめていない。

## 原因の切り分け

[スレッドとページフォルト](probe/summary.txt)は、基準版で別のプログラムも
用意し、必要に応じてそれを先に 1 回実行した。none は実行なし。
[計時器](probe.rs)は初回の前後でスレッドの minor fault とコンテキスト
スイッチを記録し、同じプログラムの 2、3 回目も測った。10 周中の
最初を除く 9 周の中央値と初回の最小・最大を[集計](probe.py)した。
[同じ処理をシステムアロケータでも測った](probe.sh)。両者を交互に測って
いないので、確保器間の優劣の判断には使わない。

[命令の集計](trace.sh)では、同じ初回計測用バイナリの出力を検算し、
Callgrind で基準版の run_with_args と変更版の invoke を測った。
変更版の出力先の型を消去する転送部分は命令数の対象外。
[集計方法](trace.py)は共有ライブラリを含む全命令数、実行ファイルの
命令数、その命令の開始アドレスが属する 64 バイト行数と 4 KiB ページ数を分ける。
run_lines64 は `Machine<false>::run` 本体だけの行数。run_copies と run_bytes は
同じ実行ファイルのシンボル表にあるその関数の個数と合計サイズ。
実行されなかった関数のサイズも含む。行数は実機のキャッシュミス回数を示さない。
[文字列連結](concat.sh)はメインスレッドの実行器で[関数の内訳](concat.py)も調べた。

[確保の検査](requests-base.tsv)はシステムアロケータで Program::run を
実行する別のドライバ。バイト列への出力も行う run_with_args とは出力経路が異なる。
[実行経路](steps-base.tsv)は計時から切り離して検査した。

## 再現

Git 履歴を含むリポジトリのルートで、未作成のディレクトリと使用可能な CPU を
指定する。Rust、C コンパイラ、GNU time、binutils、taskset、
Python 3、Valgrind の Callgrind を使用する。第 4 引数を指定すると基準版で
ページフォルトと命令の読み込みの検査を行い、第 4〜6 案では
[別の CPU での追試](confirm.sh)にも使う。第 5 引数の previous は
前回の変更前との追加比較を行う。第 3 引数を initial、second、third、
fourth、fifth のいずれかに替え、
別の出力先を指定すると中間版の構成で比較できる。

```bash
here=notes/verification/2026-12-31-first-vm
bash "$here/replay.sh" /tmp/yuami-first-vm 6 final 10 previous
bash notes/verification/2026-12-31-dense-requests/wasm.sh /tmp/yuami-first-play
bash notes/verification/2026-12-31-short-entry/play.sh /tmp/yuami-first-play
bash notes/verification/2026-12-31-portable-dispatch/play.sh /tmp/yuami-first-play
bash "$here/play.sh" /tmp/yuami-first-play
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$here/Advance.lean")
```

[再現手順](replay.sh)は個別に実行した工程をまとめたもの。実測では
専用のビルド先で既存の依存の成果物も再利用した。入力と計測用ソースの一致、
スクリプトの構文と集計を検査した。一括で最初からの再計時はしていない。

## 比較の内訳

各案で同じ基準版を使った。別々の比較の時間を引き算して各変更の寄与は算出しない。

| 変更版 | 判定材料 |
|---|---|
| [第 1 案](initial/summary.tsv) | 出力先の型を実行前に消去。整数出力に itoa を使用。レジスタの読み書きを常に共有。 |
| [第 2 案](second/summary.tsv) | 局所変数と整数リテラルの読み出し、レジスタ書き込みを展開。移植用の実行ループと組の準備をそれぞれ関数に保つ。 |
| [第 3 案](third/summary.tsv) | 範囲反復の次の要素を取得できたときにハンドラの位置を維持。 |
| [第 4 案](fourth/summary.tsv) | 先頭の最大 32 命令で要求などが見つかれば全体の変換を先に試す。範囲を格納した局所変数に対する直積列の検査も省く。 |
| [第 5 案](fifth/summary.tsv) | 連続した領域への単一の書き込みを展開。初回の範囲の展開や同値の列への書き込みを別の関数に分ける。 |
| [第 6 案](summary.tsv) | 反復の出口で単一の書き込みかを調べる分岐も実行器の中に展開。 |

第 1 案の jit/forward の cold と paths は補助計時と CPU が重なったため、
その 2 表の値は採用の根拠に用いない。範囲反復の費用を変えた第 3 案からは
[桁数、制御、保存済み文字列、複数回の再開、入れ子](ranges.py)も追加した。
[計時](ranges.sh)は paths と同じ予熱、反復数、セッションで行った。
第 4〜6 案では論理 CPU 10 に固定し first、warm、daily、main の順で
JIT 無効、有効の両方を同じ測定条件で追試した。[ナップサックの命令数](plain/knapsack-jit.tsv)
は JIT 無効の daily の初回について文字列連結と同じ方法で数えた。

[分岐統合前との比較](previous/summary.tsv)の基準版だけは aed087ae1d。
1f74072ae9 との crates 以下の差は SSA 関連の 5 ファイル。
[再現用スクリプト](previous.sh)で forward のみ実行した。ここでも各処理系を
3 回起動した。起動済みの同じプログラムを実行し続ける費用とコンパイル直後の
実行時間は独立に確認する。

## 正しさの検査

通常ビルドのテストと Cargo の検査は 750b3388c6 に実行器の変更を合わせた版で
実施した。release、検算用ドライバと Node 上の Wasm は計測時と同じ型推論を使った。
型推論の更新を取り込んだ後の速度や Node 上の実行は測っていない。

- JIT 有効で VM と値の単体検査 327 件、cps_runtime 809 件、script_bind 11 件、
  script_handler_state 18 件、script_resumed_hygiene 30 件が通った。
  JIT 無効でも cps_runtime 790 件、JIT 有効の release でも
  cps_runtime 809 件を検査した。構成間や絞り込みとの重複がある。
- [スクリプト、通常と観測付きの VM の比較](../2026-12-30-indexed-sums/check.rs)
  では[範囲 5 例](ranges.tsv)を加えた。既存の入力に加えて
  [窓幅](../2026-12-31-short-setup/windows.py)、
  [途中の再開](../2026-12-31-loop-handoff/versions.py)、
  [書き込み](../2026-12-31-ordered-stores/prefixes.py)、
  [継続](../2026-12-31-resumed-loops/shots.py)、
  [読み出し](../2026-12-31-dense-requests/versions.py)、
  [分岐](../2026-12-31-portable-dispatch/guards.py)
  の計 728 例と[深さの検査](../2026-12-30-everyday-integration/depth.rs)
  312 件を再実行し、保存した結果と照合した。
- [Playground の Wasm 版](../2026-12-31-dense-requests/play.cjs)を
  Node から呼び出し、54、31、12、[5](play.sh) 件の各集合で検算用の Wasm と
  run、rerun の出力を照合した。合計 102 件で、ソースが異なるものは 99 件。
  [範囲反復の出力](ranges-play.tsv)も記録した。ブラウザの画面操作は未確認。
- cargo fmt --check、cargo xtask check-graph、cargo check --workspace、
  yu-playground の wasm32-unknown-unknown 向け check が通った。
  Priced と letter の未使用警告がある。ワークスペース全体のテストは未実施。
- lean から `lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-first-vm/Advance.lean`
  を実行した。restore、advance の依存公理は propext と Quot.sound。
  [局所的な状態の等式](Advance.lean)の検査であり、Rust 実装全体への対応は扱わない。

## 計時量

[計画](plan.md)の拡大枠で、比較 1 組ごとに計時用 Python と 3 対の処理系の
計 7 プロセスを数えた。初回と予熱後は別の組である。計時用の起動から終了までの
時間を各フォルダの meter.tsv に残した。ビルド、検算、命令数・確保の調査、
集計を別に扱う。[処理時間と CPU 時間の集計](cohorts.py)は集合ごとに
[一覧](cohorts.tsv)にした。previous の行のみ基準が異なる。

| 版 | 組数 | プロセス数 | 合計秒 |
|---|---:|---:|---:|
| 第 1 案 | 22 | 154 | 58.24 |
| 第 2 案 | 22 | 154 | 39.93 |
| 第 3 案 | 24 | 168 | 63.69 |
| 第 4 案 | 44 | 308 | 108.65 |
| 第 5 案 | 44 | 308 | 77.59 |
| 第 6 案 | 44 | 308 | 103.68 |

6 案の比較は 1,400 プロセス、451.78 秒。これに
[命令行の診断](icache/README.md)の中断分を含めた 9 プロセス 6.58 秒、
ページフォルトの診断の予備・[基準版](probe/meter.tsv)・第 1 案で
各 2 プロセス 2.50、1.12、4.05 秒を加えた。予備と第 1 案の診断値は
結論に用いていない。計時器の起動確認 1 プロセスを 1 秒としても
合計 1,416 プロセスで約 467 秒である。
