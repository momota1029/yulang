# 順序つき代入の検証条件

[結果](README.md)・[計画](plan.md)・[再現スクリプト](replay.sh)・[設計](../../design/2026-12-30-continuation-arguments.md#複数の要素代入と途中の版)

## 実行

Linux で Git 履歴のあるチェックアウトから新しい出力先と論理 CPU を指定する。
Rust、C コンパイラ、Python 3、Node.js、Valgrind、GNU time、taskset を使う。
スクリプトは出力先の下に作った作業ディレクトリを削除し、表とログを残す。

```bash
bash notes/verification/2026-12-31-ordered-stores/replay.sh /tmp/yuami-ordered 6
```

WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6 に固定。Rust 1.100.1、
Python 3.14.4、Node.js 26.14.0。旧版 47accbe3dd（base）、中間版 20373bdbff（phase）と fac77dde56（reuse）、
最終版 036f8af2a5（各比較の jit）とも
`cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib`
で作成した。jit は比較用の名前で、両側とも JIT 有効。ビルドの並行実行がある。
同じ組で実行順を入れ替え、小差から優劣を判断しない。

[入力](cases_multi.py)は[前回](../2026-12-31-loop-handoff/cases_order.py)の
22 本に overlap、dual、four、suspend を加えた。全て答えは実行ごとに照合した。
[計時](measure.sh)では起動、ソース読込、コンパイルを除く。ディスクキャッシュは
無効、Yuami は mimalloc を使い VM の生成から答えの出力バッファへの書き込みまでを測る。
各段階で初回と予熱後の比較を各 2 度実施した。日常例と他言語比較は各 1 度、最終版のみ各 2 度。

- [初回](../2026-12-31-first-traversal/cold.py)は新しいプログラムとスレッドで
  各 7 回、3 セッション。速度比はセッションごとの中央値の比の中央値。
  全体の中央値同士の比とは異なる場合がある。範囲は各セッションでの比の最小・最大。
- [予熱後](../2026-12-31-recursive-code/measure.py)は同じプログラムを 16 回予熱後、
  16 回ずつ 6 組、3 セッション。4 回ごとに処理系を切り替え、各組の中央値から
  セッションの中央値を求める。速度比は 3 セッションの中央値同士の比。
  合計時間の比較には予熱も含む。日常例 16 本も同じ条件で測る。
- [Python](peers.py) と [Node](peer.mjs) との比較も予熱後と同じ回数で、
  各回に配列の構築、整数の文字列化と改行を含む。Python はリストの反復、
  Node は Array の fill で初期化する。途中の版について必要な要素だけを退避する。
  Yuami は配列の版全体を束縛して更新後に読み出す。整数の表現や呼び出しの費用は
  言語によって異なる。Node の最適化完了までは調べていない。

## 時間と独立の観測

- [初回の命令数](profile.sh)は Callgrind で [count::measured](../2026-12-30-architecture-trials/count.rs)
  とその呼び出し先を数えた。local は局所反復、ssa_plan は SSA の計画取得、
  ssa_run は SSA の portable::run、expand は Fill::take_words、copy は
  V::copy_int_words、checked_loop は無変更で通過できる区間等の探索。
  各列は重複し、インライン化の影響を受ける。繰り返し転送命令も展開して数える。
- [確保要求](../2026-12-31-node-storage/alloc.rs)は予熱を外し、初回に System へ
  転送した要求を数えた。bytes は再確保後の大きさを含む累計。peak は実行開始時からの
  生存バイト数の差の最大値。スタックとアロケータの管理領域を除く。
- [反復数](../2026-12-31-loop-handoff/steps.rs)では 16 回予熱後の観測モードの
  局所反復数と、別実行での SSA 反復数を調べた。観測モードでは SSA は無効。
  [機械語の使用状況](../2026-12-31-loop-handoff/native.rs)は VM を毎回作り直し、
  同じプログラムを 112 回実行する中で局所反復と SSA の反復数を記録した。

## 検算

[26 本](answers.tsv)はスクリプト実行、通常実行、観測実行で照合し、
[12 通りの深さ](depth.tsv)で通常実行と観測実行の出力またはエラーを比較。
[途中の版](prefixes.py)は長さ 1,023、1,024、1,025、6,889、添字の進み方
3 通り、停止位置 11 通りの [132 例](prefixes.tsv)で Python の独立計算と比較した。
[単一代入の 84 例](../2026-12-31-loop-handoff/versions.tsv)と
[キューとスライスの 44 例](../2026-12-31-short-setup/windows.tsv)も照合した。

[送信の 5 例](effects.py)は 2,048 回の各反復で同じ配列を 2 回更新する。
once は整数を送って一度再開し、twice は単位値を送って二度再開する。
末尾の数字は 0 起点の送信位置。比較には 47accbe3dd と fac77dde56、
47accbe3dd と最終版の組を用い、予熱後の条件を使った。
[答え](effects-answers.tsv)は単独のスクリプト、通常・観測両方の実行で照合した。
[旧版](effects-base.tsv)・[中間版](reuse/effects-jit.tsv)・[最終版](effects-jit.tsv)
で機械語を使った反復数と送信回数を記録した。

[Ordered.lean](Ordered.lean) は `lean/` から
`lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-ordered-stores/Ordered.lean`
で検査した。公理の出力では read、preflight、reuse はなし、latest は propext と
Quot.sound。モデルは有効な位置の語の参照、同一添字の照合、値に依存しない
事前検査、同じ純粋計算の再利用を扱う。実行器の変換全体、効果ハンドラの選択、
実際のメモリ操作との対応はこの証明に含まない。

## 実装の検査

- 最終版で `cargo fmt --check`、`cargo xtask check-graph`、
  `cargo check --workspace --offline --locked` を実行した。
- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::'`
  で内部テスト 313 件、同じ機能で `--test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind`
  により 791、11、18、30 件が通った。
  計測した release ライブラリに直接リンクした cps_runtime 791 件も通った。
- `cargo test --offline --locked -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops::`
  で JIT 無効の 167 件が通った。
- `cargo check --offline --locked -p yu-playground --target wasm32-unknown-unknown` も通った。
  ブラウザでの実行は未検査。組版の Priced と letter に未使用の警告が出た。
- 再現スクリプトの入力生成と計数用ソース、差し替えるパスを計測時と照合した。
  再現スクリプトから全ビルドをやり直す検査はしていない。

## 計時予算

[第 1 段階](phase/meter.tsv)・[第 2 段階](reuse/meter.tsv)・
[最終版](meter.tsv)・[最終版の追加測定](second/meter.tsv)の合計は 83.75 秒。
各計測は処理系の子プロセス 6 個と制御する Python 1 個で、23 組、計 161 プロセス。
他言語比較の Python は制御プロセス自身で動かす。計時しない検算と命令数、
ビルドと集計は除いた。最終版の 1 度目の測定中、1 分間の負荷平均は
開始時 25.25、終了時 19.45。追加測定の開始時 16.68、終了時 15.71。
局所反復と SSA の選択を変更した最終版では local の命令数はその中から
呼んだ SSA も含む。
