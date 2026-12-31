# 配列の更新後の読み取りの検証

[結果](README.md)・[計画](plan.md)・[再現スクリプト](replay.sh)・[設計](../../design/2026-12-30-continuation-arguments.md#局所反復での書き込み後の読み取り)

## 条件

Git 履歴のある Linux のチェックアウトで、新しい出力先と論理 CPU を指定する。
Rust、Python 3、Node.js、OCaml、C コンパイラ、Valgrind、GNU time、taskset を使用する。
スクリプトは作業用の一時ディレクトリを削除し、表とログを指定先に残す。

```bash
bash notes/verification/2026-12-31-loop-handoff/replay.sh /tmp/yuami-handoff 6
```

旧版 `96c7c8550d`（base）と中間版 `4552978f73`、最終版 `ef1c867417`（各比較の jit）はいずれも
`cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib`
でビルドし、別プロセスで実行した。旧版はビルド済みのライブラリの鮮度を
Cargo で検査して使った。WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定、
Rust 1.100.1、Python 3.14.4、Node.js 26.14.0、OCaml 4.14.2。
ビルドの並行実行があるため、同じ組で実行順を入れ替え、小差を採否の根拠にしない。

[入力](cases_order.py)は[前回の 18 本](../2026-12-31-short-setup/inputs.py)に
更新前後の参照（snapshot）、最初の代入の直後に終わる分岐（handoff）、
効果の送信と再開（resume）、2 回の代入（paired）を加えた。
[計時](measure.sh)ではディスクキャッシュを無効にし、Yuami は mimalloc を使用した。
起動・ソース読み込み・コンパイルを除き、VM の作成から答えを出力バッファに
書くまでを測る。答えを毎回照合する。

- [初回](../2026-12-31-first-traversal/cold.py)は新しいプログラムとスレッドで
  各 7 回を 3 セッション。セッションごとの中央値から旧版と変更版の比を求め、
  その中央値と範囲を報告する。所要時間の中央値同士の比とは異なる場合がある。
  別の実行で初回に SSA の機械語生成・再利用・実行がないことを調べる。
- [予熱後](../2026-12-31-recursive-code/measure.py)は同一プログラムで
  4 回ごとに切り替え、16 回予熱後に 16 回の中央値を 6 組取り、その中央値を
  1 セッションの値とする。3 セッションの中央値同士の比と、各セッション内の
  比の範囲を示す。合計時間には予熱も含む。日常例 16 本も同じ条件で測る。
- [Python と Node](peers.py) との比較でも 4 回単位で処理系を交代し、同じ予熱、
  組数と集計を使う。各言語で配列を新たに作り、整数の文字列化と改行を含める。
  Python はリストの反復、[Node](peer.mjs) は通常の Array の fill を用いる。
  snapshot ではどちらも必要な 1 要素を代入前に保存する。Yuami 側は配列の値を
  束縛し、参照する要素を代入後に読む。答えは同じだが実装や呼び出しの費用は異なる。
  Node の最適化完了までは確認していない。
- [組の集計](../2026-12-31-branch-rows/compare.py)は 4,096 組を扱う 12 例。
  ネイティブコンパイルした OCaml List と両版の初回を各 7 回、3 セッション測る。

## 時間と独立の観測

- [命令数](profile.sh)は Callgrind で[最初の実行](../2026-12-30-architecture-trials/count.rs)
  を数えた。first_run は count::measured、local は local_range、ssa_plan は
  SSA の計画取得、ssa_run は SSA の portable::run、expand は Fill::take_words、
  copy は V::copy_int_words の呼び出し先を含む。列の値は重複する。
  インライン化の影響を受け、繰り返し転送命令も展開して数える。
- [確保要求](../2026-12-31-node-storage/alloc.rs)は予熱を外し、初回のヒープ確保を
  System に転送して数えた。bytes は再確保後の大きさを含む累計、peak は実行開始時からの
  生存バイト数の差の最大値。スタックやアロケータの管理領域は含まない。
- [反復数](steps.rs)は 16 回予熱後に、別々の実行で SSA の反復・送信・停止・
  巻き戻しと、観測モードの局所反復・その機械語実行分・途中停止を調べる。
  観測モードでは SSA を使わない。SSA の反復数には最後に終了を判定した回が
  含まれる場合があり、局所反復は確定した回だけを数える。

## 検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-loop-handoff/Forward.lean)
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops:: --test-threads=2
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

[Forward.lean](Forward.lean) の 2 補題について表示された公理は
`propext` と `Quot.sound`。範囲内の読み取りと同じ添字での確定を扱う。
Rust の変換器、機械語、効果の実装との対応は未証明。Lean 全体のビルドは対象外。

## 中間版からの再測定

[中間版の記録](phase/meter.tsv)は `4552978f73` までの変更を旧版と比べたもの。
配列の JIT を再利用する前の費用を残すため、同じ条件で最終版も旧版と比較した。
表の計画と配列の計画は幅で区別する。表の LRU と合わせて 1 スレッド最大 8 件。
実行中の VM は呼び出し先を保持するため、表から外れたモジュールも実行中は生存する。
配列では上限 256 回以上の区間で同じ計画を探す。未登録なら確定した反復が
累計 256 回に達した時点で登録し、8,192 回に達した後の呼び出しから機械語を使う。
有限で 32,768 回以上なら従来どおり最初から生成を試みる。定数列と書き込み可能な
整数範囲では、残りがあるとき先頭の 1 回を直接評価する。表と観測モードでは
従来の生成条件を保つ。

[通常実行の内訳](native.rs)は同じスレッドで 1 プログラムにつき新しい VM を
112 回作り、毎回出力を照合し、生成の前後を含む 12 回分を保存する。
この表に限り local と local_native を同じ通常実行で記録する。

## 公開用の履歴と計測した版

計測後に main に入った 3 件の変更を取り込み、実行器の 2 件をそれぞれ
`e43d5a39d6` と `30bbfaafaa` として載せ直した。再現スクリプトでは
`96c7c8550d` のソースに公開用の履歴から該当する実行器とテストのファイルだけを
上書きする。比較した両段階のソースと一致することを Git で検査した。
その後の `1b86ff3d63` は JIT 無効時の未使用 import の警告を除く。

[中間版](phase/meter.tsv)と[最終版](meter.tsv)は合計 105 計時プロセス、
制御する Python プロセスを含めて 121 プロセス、40.93 秒。
最終版で初回の後退が見られた例に対しては、[入力順を反転](reverse.py)した
追試も行った。初回と同じプロセス数、各 7 回、3 セッションで測定した。

## 結果の照合

[22 本](answers.tsv)のスクリプト実行、通常実行、観測実行の出力を照合した。
[深さを変えた検査](depth.tsv)で通常実行と観測実行の結果またはエラーを
12 通りずつ計 264 組で比較した。[更新前後の値の検査](versions.py)では
長さ 1,023、1,024、1,025、6,889、添字の進み方 3 通り、打ち切り位置
0、1、30、31、32、33、75 の [84 例](versions.tsv)を独立に計算した値と照合した。
[以前のキューとスライスの 44 例](../2026-12-31-short-setup/windows.tsv)も照合した。
全て一致し、中間版と最終版の間でもこれらの表に差はなかった。

最終版で実行系と値の内部テスト 310 件、JIT 有効の cps_runtime 781 件、
状態・再開・束縛の 59 件、JIT 無効の局所反復と SSA 157 件が通った。
計測した release ライブラリに直接リンクした cps_runtime 781 件も通った。
Wasm は yu-playground の cargo check のみでブラウザ実行は対象外。
型検査などの変更を取り込んだ後、書式、依存グラフ、workspace の cargo check、
JIT 有効の cps_runtime 781 件と状態・再開・束縛の 59 件を再検査した。
