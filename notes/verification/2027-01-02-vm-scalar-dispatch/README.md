# 文字列比較で通る VM の命令

**両案とも採用を見送った。** 数式の VM 実行で、初回の区間準備は命令数の 1.52% を
占めた。文字列の等値比較を直接実行する第二案で、CLI 全体の命令数は数式で 1.62%、
本文で 0.67% 減った。一方、最後に複数回の実行をまとめた比較では本文が 5.4% 遅くなり、
どちらを先に測っても速くなったのは 16 組中 5 組。数式の短縮も測り方で逆転した。
実行器は従来のままとし、回帰テスト、[試作の差分](comparison.patch)と測定結果を残す。

## 計数と対象

[前回](../2027-01-02-print-blocks/README.md)の数式原稿で、最初の実行に移した命令の準備と、
毎回実行する命令の費用を調べた。[計画](plan.md)に従い、[計数用ビルド](probe.sh)で
チェック済みの制御命令の位置と実際に通った順序を記録した。初めて到達した区間の
準備のために同じ命令を取り直した場合は 1 回と数える。直前の命令が消費した分岐は
独立した取り出しに数えない。[集計](pairs.py)と[結果](pairs.csv)はキャッシュを無効にし、
ソースから検査した debug 版。配布版の回数とは別に扱う。

| 入力 | 全取り出し | 二項演算 | 文字列の等値比較 | 左がレジスタ、右が定数 |
| --- | ---: | ---: | ---: | ---: |
| 別行数式 32 本 | 1,942,227 | 340,973 | 199,119 | 199,061 |
| 英文 163 段落 | 575,221 | 70,047 | 52,831 | 52,805 |
| [小数表 4,096 行](../2027-01-01-vm-literals/rows.yu) | 141,557 | 38,976 | 4,096 | 4,096 |
| [変数の当てはめ](../../../examples/22_variable_fit.yu) | 18,478 | 3,555 | 56 | 56 |

数式で最後の列のうち、直後の Unless が比較結果を条件に使うのは 84,882 回
（immediate_guard）。それ以外で次に取り出した代入が比較結果を条件に持つのは
43,223 回（choose_on_result）。値の候補として持つものなどは 68,756 回
（result_operand）。候補には選ばれない側も含む。比較の直後が分岐のときだけに
限定すると、残りの比較では二項演算の振り分けがそのまま残る。

## 試作の範囲

- [Binary::evaluate](../../../crates/yu-core/src/recursive/branch/vm/select.rs) は従来と同じ順序で
  レジスタまたは定数の位置から両辺を読む。TextEq であれば、その場で
  [試作の共通の等値比較](comparison.patch)を使い、
  Op::borrowed と compare_or_append の演算選択を省く。レジスタ同士や定数同士も同じ扱い。
  演算が違えば従来どおりに振り分ける。追加は準備済みの二項演算あたり種類の検査 1 回。
  命令の種類・大きさ、保存形式、準備の走査、ヒープ確保は変わらない。
- 編集や実行の間で文字列の内容を保持しない。タグ付き、範囲外、種類違いで直接実行が
  できなければ、書き込む前に元の初期化式に戻る。通知、退避、書き込みと分岐の順序、
  効果と再開の入口、深さの扱いは従来どおり。
- [オペランドの検査](../../../crates/yu-core/src/recursive/branch/vm/select/tests.rs)で
  定数・レジスタの全組合せの一致と不一致、通知を拒否する場合を調べる。
  [境界の検査](../../../crates/yu-core/src/recursive/branch/vm/select/tests/blocks.rs)は
  PC 63 の比較から PC 64 の分岐に進み、同じ命令列で入力を差し替える。
  「雪」「雨」と末尾にヌル文字を加えた「雪」を区別し、未到達区間の状態も検査した。
  通常の本体と配布用の保存から戻した本体の両方を使う。

### 核との関係

[TextGuard.lean](TextGuard.lean) は [JumpOperand の Binary.eval](../../../lean/Yulang/JumpOperand.lean)
の textEq が真偽値を返す場合と、直接比較の成否・結果が一致することを確認する。
[BitStore.store_next](../2027-01-02-slot-lifetime/BitStore.lean) を使い、入力の読み出し失敗、
通知・退避の失敗、書き込みと直後の条件分岐までを含めて照合する。
[検査](check.sh)で compare と compare_store の公理は propext、Classical.choice、Quot.sound。
Rust の文字列表現、命令の認識、直接実行できない場合のフォールバック、VM 全体と
モデルの対応は範囲外。言語仕様や核の規則に変更はない。

## 比較

### 第一案

[Callgrind](first/edges.csv) で Op::borrowed の呼び出し回数は本文が
73,576 → 20,580、数式が 362,749 → 163,532。配布版でもソースからの計数と同様に
文字列比較が多かった。ただし Binary::evaluate がインライン展開されなくなった。
本文 70,212 回、数式 341,209 回の呼び出しが発生した。[Cachegrind](first/counts.csv)
で CLI の Ir は本文 553,878,534 → 551,719,641、数式 863,948,163 → 856,900,771。
[perf](first/cpu.csv) でも数式でこの関数に 33/1,665 標本が集まった。

並行ビルド中の負荷平均 10.97。[2 回続けて生成](first/twice.csv)したとき、数式の
初回は 80.26 [56.30, 128.78] → 81.44 [59.26, 116.95] ms。
[再実行](first/vm.csv)の組ごとの短縮率の中央値は数式 −2.2%、本文 +0.7%。
[CLI 全体](first/wall.csv)は本文 68.18 [60.89, 104.07] → 75.19 [64.18, 99.70] ms、
数式 114.36 [103.28, 269.41] → 117.92 [102.86, 151.50] ms。
[印刷部分](first/intervals.csv)の CPU 時間も数式では 3 組とも増えた。
命令数は減っても、実時間の短縮は確認できなかった。

### 第二案

第一案との差は Binary::evaluate に付ける指定を inline から inline(always) に
変えたことだけ。文字列比較を呼び出し元に展開し、二項演算ごとに大きな Exit<Value> を
受け渡す関数が生じるのを避ける。ここでの効果はコンパイラ、対象とビルド条件に依存する。

| 配布版の原稿 | Op::borrowed の呼び出し回数 | 区間の準備の Ir | 印刷部分の Ir | CLI 全体の Ir |
| --- | ---: | ---: | ---: | ---: |
| 本文 | 73,576 → 20,580 | 2,166,706 → 2,166,706 | 278,848,231 → 275,169,537 | 553,878,534 → 550,188,286 |
| 数式 | 362,749 → 163,532 | 7,716,077 → 7,716,077 | 586,526,066 → 572,602,136 | 863,948,163 → 849,984,689 |

[Callgrind](edges.csv) の印刷部分は [CLI の実行コールバック](../../../crates/yu-core/src/bin/yuami.rs)
で、区間準備はその内数。基準版の数式で run_session は 507,638,801 命令。
準備 424 回に使った命令は呼び出し先込みでその 1.52%。第二案でもこの部分の命令数は同じ。
両案とも run_session がインライン化され、第一案で現れた Binary::evaluate への呼び出しは
第二案ではなくなった。[perf](cpu.csv) で数式の Op::borrowed と compare_or_append に
集まった標本は合計 56/1,362 → 44/2,745。負荷が異なるため標本数で時間を比較しない。

[Cachegrind](counts.csv) の CLI 全体の Ir は本文 0.67%、数式 1.62% 減った。
間接分岐の回数は数式で 10,909,150 → 10,510,813。一方で模擬した予測失敗は
1,932,861 → 2,198,982 に増えた。実機の分岐予測失敗回数との対応は未確認。

[CLI の時間](wall.csv)は負荷平均 11.34 での再測定。単位 ms、中央値 [最小, 最大]。
同じ組内での短縮は本文、数式ともに 2/5。
最大 RSS は本文 104.07 → 105.78 MiB、数式 106.26 → 107.74 MiB。
[GDB の印刷部分](intervals.csv)は本文 51.38 → 39.05 ms、数式 78.26 → 93.04 ms。
変えていない読み込み部分も本文 18.28～80.48 ms と大きく振れた。

| 原稿 | 変更前 | 第二案 | Typst |
| --- | ---: | ---: | ---: |
| 本文 | 66.87 [62.13, 70.96] | 66.66 [60.47, 87.80] | 97.27 [87.71, 104.93] |
| 数式 | 111.89 [98.16, 124.46] | 112.76 [100.95, 121.07] | 95.09 [88.35, 110.20] |

### 最初の実行と繰り返し

[復元ごとの 2 回](twice.csv)で数式は初回 56.10 → 55.36 ms、次回 55.90 → 54.48 ms。
同じ組で初回のほうが遅かったのは変更前 8/16、第二案 11/16。
各組で初回から次回を引いた値の中央値 [最小, 最大] は変更前 0.22 [−20.75, 6.23]、
第二案 2.31 [−4.88, 15.75] ms。準備で使った命令数だけでは時間差を説明できない。

[32 組の再実行](vm.csv)では組ごとの短縮率の中央値が数式 +0.3%、本文 +3.1%。
[3 版を同時に比べる](compare.py)ために、6 通りの順序を同じ回数ずつ使って
[再実行 60 組](three-vm.csv)と[復元ごとの 2 回を 24 組](three-twice.csv)測った。
下は各組の 1 − 比較対象 / 基準を求めた後の中央値。最後の列は第二案で短縮した組数。

| 入力 | 第一案 | 第二案 | 第二案の短縮 |
| --- | ---: | ---: | ---: |
| 数式 | −3.2% | −1.7% | 21/60 |
| 本文 | −1.4% | +1.6% | 33/60 |
| 小数表 | −1.9% | +8.1% | 36/60 |
| 変数の当てはめ | −4.6% | −4.4% | 22/60 |
| 効果（別経路） | +0.7% | −2.4% | 26/60 |
| 集計（別経路） | −0.1% | −0.8% | 27/60 |

負荷平均は 8.74 → 12.02。他の組版も並行し、24 組で数式の初回は変更前だけでも
69～228 ms に振れた。第二案の短縮は 12/24 組。前回の初回実行の悪化と
間接分岐の関係は確定できない。

### 複数回の実行をまとめた比較

[最後の比較](batch.csv)は負荷平均 7.51 → 8.52。予熱 1 組と 32 組の交互実行で、
[1 標本に含める実行回数](batch.py)を増やした。単位は 1 回あたりの ms、中央値 [最小, 最大]。
短縮率は各組で比を求めてから中央値を取った値で、負なら時間が増えたことを示す。

| 入力 | 回数 | 変更前 | 第二案 | 短縮率 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 数式 | 3 | 77.55 [59.29, 102.32] | 70.38 [56.51, 106.33] | +5.1% | 19/32 |
| 本文 | 8 | 22.16 [16.66, 27.00] | 23.57 [17.26, 27.86] | −5.4% | 10/32 |
| 変数の当てはめ | 128 | 0.964 [0.764, 1.776] | 0.906 [0.793, 1.317] | +4.8% | 21/32 |

本文は基準版を先にした組と後にした組の双方で遅くなる傾向があった。
3 版比較での本文の 2 回目も 24 組中 6 組しか縮まらず、組ごとの短縮率の中央値は −11.8%。
一方、短い再実行単位では本文の中央値が好転した。並行実行の影響や、機械語の配置、
分岐予測との関係は分離できていない。実時間の悪化が生じる条件が残るため、
命令数の減少だけを根拠に採用するのは避けた。

### 値をまとめて選ぶ位置

[配布版の呼び出し](edges.csv)で、数式の Slot::copy_scalar は 933,925 回、
呼び出し先を含め 45,573,248 命令。うち Selection::execute からの呼び出しは
587,610 回、29,933,836 命令（selection_copy）。この内数は両案で変化しなかった。
本文でも 123,880 回のうち 52,033 回がここから来ている。

[ソースから検査した版の各位置](sites.csv)では、リストを除いた Pairs と Rows の
幅と実行回数を掛け、合計の半分以上を占める位置を大きい順に求めた。

| 入力 | 実行した位置 | 選択した要素 | 半分に達する位置数 | その要素数 |
| --- | ---: | ---: | ---: | ---: |
| 数式 | 182 | 587,609 | 10 | 294,336 |
| 本文 | 70 | 52,032 | 2 | 27,120 |
| 変数の当てはめ | 13 | 303 | 4 | 192 |

数式では幅 28 だけで 311,808 要素。直後に同じ幅の選択を取り出した分は全幅を
通じて 181,802 要素（width × next_same_width の合計）。これは命令の実行順に
基づく集計で、後の選択が前の出力を使うかどうかは未確認。
[以前の整数転送](../2027-01-02-integer-transfers/README.md)で 1 要素ごとの処理を変えた際は
安定した改善が得られなかった。次の調査候補は、この少数の位置で選ばれた値のうち、
上書きまでに読む要素と、退避や効果の再開で必要になる要素を分けて数えること。

## 測定条件と再現

- [基準版 8b65d1f036](https://github.com/momota1029/yuami/commit/8b65d1f036003c5e482cf36bf3c95b78dff77fb1)
  のコピーに対象の Rust 差分だけを載せた。Linux 6.18.58.1 x86-64 WSL2、
  Core i7-12700 の CPU 8、rustc 1.100.1、Typst 0.15.1、Valgrind 3.26.0。
  scripts/release/build-checked.sh --bin yulang による syntax,pdf の release。
  SOURCE_DATE_EPOCH=1800000000、組版用の 8 書体は共通。OS のページキャッシュは保持。
- [実際の入力](../2026-12-30-typesetting-costs/pages.py)と
  [CLI の計測](../2027-01-02-print-blocks/wall.py)は前回と同じ。
  版ごとに毎回空の XDG_CACHE_HOME を作り、配布用組版データを使って起動から PDF 保存・
  終了までを測る。予熱 1 組と本測定 5 組。Typst は版面と書体が異なる参考値。
  [GDB](intervals.py) は予熱 1 組と本測定 3 組。実行中の同じスレッドの schedstat を読む。
  インライン化で内部の関数境界が変わったため、execute_ns は両版の yuami::invoke の
  closure#16 を使った。書体や PDF 出力を含む印刷の処理で、前回の Script::execute と
  区間が異なる。デバッガの影響を含む。
- [最初の 2 回](twice.py)では 1 組ごとに [配布用の原稿を復元](fresh.py)し、
  同じ Script と描画器で 2 回文書を生成する。初回と次回の差には区間の準備以外に
  アロケータや他のキャッシュの状態も含む。予熱 1 組と本測定 16 組。
  [再実行](../2027-01-01-vm-literals/bench.py)は
  [同じ実行先の選択](../2027-01-02-print-dispatch/worker.py)で予熱 1 組と本測定 32 組。
  1 標本あたり本文 2 回、小数表 3 回、効果と集計は各 256 回、ほかは各 1 回。
  毎回新しいレジスタを使う。コンパイル、復元、最終の PDF 保存、検算は時間に含めない。
  試行ごとの順序は CLI、GDB、文書生成とも組ごとに反転。trial 0 は予熱。
- [perf](../2027-01-02-print-initializers/profile.py) は原稿と版ごとに各 3 起動、
  task-clock:u、5,003 Hz。[集計](../2027-01-02-print-initializers/decode.py)は
  実行位置の標本が 3 個以上あるシンボルを掲載。
  [Cachegrind](counts.py) と [Callgrind](calls.sh) は原稿と版ごとにそれぞれ 1 起動。
  前者の Ir はシンボル単独の動的命令数で、分岐予測はシミュレーションによる。
  後者の [呼び出し集計](edges.py) は呼び出し先の処理も含み、行どうしは重なる。
  2 ツールの総命令数は異なり、比較は同じツール内に限る。
  基準版の 3 種類のプロファイルを 2 案の比較で共有した。

### 計測枠と照合

[計画](plan.md)の 200 起動を使った。経路計数 4、perf 18、Cachegrind と Callgrind 各 6、
GDB 32、CLI 72（Typst 24 を含む）、2 版での再実行と復元 32、3 版の比較 24、最後の比較 6。
ビルド、集計、正誤検査を除く計時合計は約 5 分で、上限の 8 分以内。

- [配布データ 6 件](records.csv)は長さと SHA-256 が第一案、第二案ともに基準版と一致。
  CLI、GDB、各プロファイルで得た Yuami の PDF 110 件と経路計数用の 2 件は、
  同じ原稿内で SHA-256 がすべて一致した。数式は
  `c1c913ba1cedffc885ec2f8e1c986f132d624ccf9ad8ae924133698bf40ad8ab`、
  本文は `28d74afbd565edbc2cb83205bd417299d53095bd4feb2eff65127b38424f720f`。
  [文書生成と再実行](report.py)では、予熱を含む 2,660 標本で入力と実行回数が
  同じなら検算値が一致した。Typst とのバイト一致は検査対象に含めていない。
- 両案で対象のライブラリ 226 件（計時専用の 1 件を除く）、統合 11 件、書体を
  指定した組版 2 件、既定機能なし 13 件が通った。最初に実行した 19 件は 226 件の内数。
  第二案では [配布ビルドでの CLI 検査](../2027-01-01-print-restore/check-bundled.sh)
  で別に 17 件が通った。試作を外した後にもライブラリ 226 件と既定機能なしの 13 件、
  整形、依存グラフ、ワークスペースと Wasm の検査を行った。既存の未使用警告は
  Priced と letter。全テスト、ブラウザ実行、他の OS での挙動は未確認。

### 検査コマンド

リポジトリのルートから実行する。fonts は上記 8 書体のディレクトリの絶対パスを指す。
Lean の確認には先に lean/ で lake build Yulang.JumpOperand を済ませる。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 RUST_MIN_STACK=67108864
cargo test --locked -j3 -p yu-core --features syntax,pdf --lib -- recursive::branch::vm::select::tests:: recursive::branch::vm::tests::direct_numbers --test-threads=2
cargo test --locked -j3 -p yu-core --features syntax,pdf --lib -- script::cache:: script::document:: script::word_tests:: script::scalar_calls::tests:: script::control:: script::effects::emit::tests:: script::effects::shared::tests:: script::flow::strict_exit_replay:: script::rows::graph::certificate::check_collector_graphs script::tree_tests:: recursive::branch::numbers:: recursive::branch::image:: recursive::branch::specialize:: recursive::branch::vm::tests:: recursive::branch::relocation:: recursive::branch::vm::select:: recursive::branch::vm::word:: recursive::branch::vm::sum:: recursive::branch::vm::deferred:: recursive::branch::vm::handlers:: --test-threads=2
cargo test --locked -j3 -p yu-core --features syntax,pdf --test script_handlers --test yumark_chapters --test yumark_session --test cli_test_runner --test script_paper_inputs -- each_shot_restores_private_registers pending_work_survives a_junction_retries deferred:: repeated_math_after_edits a_deferred_figure one_test_and_one_initialization test_names_and_imported_dependencies repeats_share_the_answer the_initial_render_does_not native_metrics_preserve --test-threads=2
YUMARK_FONTS="$fonts" cargo test --locked -j3 -p yu-core --features syntax,pdf --test yumark_session -- --ignored repeated_math_after_edits a_deferred_figure --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --locked -j3 --workspace
cargo check --locked -j3 -p yu-playground --target wasm32-unknown-unknown
cargo test --locked -j2 -p yu-core --no-default-features --lib -- recursive::branch::image:: recursive::branch::specialize:: recursive::branch::vm::tests:: --test-threads=2
bash notes/verification/2027-01-02-vm-scalar-dispatch/check.sh
```

### 計測コマンド

[再現スクリプト](replay.sh)の出力先は未作成のディレクトリを指定する。
FIRST=1 で第一案を選べる。第二案で COMPARE=1 を指定すると、3 版の比較と最後の
2 版のまとめ測定も行う。必要なのは基準版を含む Git の履歴、Cargo、rustfmt、
Python 3.10 以降、Node、書体、Typst、Poppler、nm、Python 対応 GDB、Valgrind と
perf のユーザー空間の計測権限。GDB はこのビルドのシンボル、レジスタと Vec の配置に依存する。
各工程は個別に実行し、一括スクリプトは構文と版の復元を確認した。
計測済みのデータの集計は最後の行を除いた部分で実行できる。

```sh
here=notes/verification/2027-01-02-vm-scalar-dispatch
for dir in "$here/first" "$here"; do
    python3 -B notes/verification/2027-01-01-vm-literals/summary.py "$dir/vm.csv" "$dir/twice.csv"
    python3 -B notes/verification/2027-01-02-print-inflate/summary.py "$dir"
    python3 -B "$here/report.py" "$dir"
done
python3 -B notes/verification/2027-01-01-vm-literals/summary.py "$here/three-vm.csv" "$here/three-twice.csv" "$here/batch.csv"
CPU=8 COMPARE=1 bash "$here/replay.sh" /tmp/yuami-scalar-dispatch
```
