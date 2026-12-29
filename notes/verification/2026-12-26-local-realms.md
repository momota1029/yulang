# ローカルライブラリの選択とロックの検査

2026-12-26。対象は [言語仕様 §2.4 と §2.6](../../spec/02-declarations.md) と
[モジュール解決器と核の対応](../design/2026-12-26-local-realms.md)。
[実行例](../../examples/realm-band-cache/README.md) はライブラリと原稿を一時ディレクトリに
コピーし、`YULANG_LIB_DIR` をその中に置く。

## 解決と保存

- 作例では 1.9.12 に固定した原稿が `blue`、同じ補助ファイルを読む未固定の原稿が
  `trial red`、別名で両方を読む原稿が `blue` と `red` を出力した。
  `lock --update` の後は最初の原稿が `red` になった。記録はこの原稿だけに残った。
- 空白と日本語を含む一時ディレクトリを二つ作り、それぞれを `HOME` として、
  `YULANG_LIB_DIR` を指定せずに同じ作例を試した。`paper.yu` を 1.9.12 に固定し、
  プロジェクトだけをロックごと別の場所にコピーした。移動先に 1.9.13 しかないと、
  `trial.yu` は `trial red` を出力し、`paper.yu` は出力前に失敗した。1.9.12 を
  登録し直すと `blue` で再現した。移動先だけを更新すると、元は `blue`、移動先は
  `red` となった。
- 版を別々に選んだ `struct` 同士の型エラーで二つの版が表示された。
  同じ版の同じ band に対する複数の要求では初期化を一度だけ実行した。
  版によって異なる中置演算子の結合力も、入口のロックに従った。
- [インストール](../../crates/yu-core/tests/cli_realms/install.rs) では全ファイルのうち
  使われていない `.yu` だけの変更、以前の配布物の内側になる登録名、管理先の
  シンボリックリンクを含めて検査した。固定版 Y2 の `a58eefc31:crates/sources/src/realm.rs`
  を別の Cargo プロジェクトでそのまま動かし、旧形式のスナップショットも読み込んだ。
  Y2 のコンパイラ全体との互換性は対象外である。
- 2 プロセスが同じ名前と版を同時に登録する試験を、一時ディレクトリに分けた配布元で
  行った。内容が同じ 1 組では両方が成功し、内容が異なる 2 組ではいずれも片方だけが
  成功した。2 本の band から読み出した値がともに成功した側の値であること、
  再登録の成否が同じであることを調べた。
- [ロック](../../crates/yu-core/tests/cli_realms/lock.rs) では型エラー、実行中の失敗、
  最初の出力後のプロセス中断、実行中の別の更新を検査した。
  保存時の競合では後から書こうとした処理が非ゼロで終わり、出力を繰り返さなかった。
  複数の原稿を並行して固定したときはすべての記録が残った。
- `run --print-roots --lock` と、`--` より後に `--lock` や `--update` を置く場合を
  通常版と PDF 構成で試した。後者ではロックを作らず、引数をそのまま渡した。
  再実行では固定済みの版を維持し、異なる引数を渡せた。補助検査の初版では
  `say` による引数列の表示にも引用符を想定した。
  [引数の表示](../../crates/yu-core/tests/cli_cps/host.rs) と
  [式の結果の表示](../../crates/yu-core/tests/cli_cps.rs) に合わせ、
  引数 `a` のときの `say` の出力 `[a]` と `--print-roots` の結果中の `["a"]` を区別した。
- [キャッシュ](../../crates/yu-core/tests/cli_realms/cache.rs) の再利用時も間接の要求を
  記録し、古い候補が無効になったときは途中までの要求を破棄した。保存済みの版と
  ソースを照合できない場合は、プログラムの出力前に診断した。
- [章の経路](../../crates/yu-core/tests/yumark_chapters.rs) では、初期の変更で
  既存の `author/title::section_n` が `Unsupported(UseTree)` になった。
  字句的な経路と別の band の経路を区別した。元のテストを保ち、`\embed` と
  `use` の別名のどちらも同じ版と公開範囲を見ることを追加で検査した。
- [単一ソースの実験実行](2026-12-22-cps-stats.md) はモジュールを
  連結しない。新しい検査で当初仮定したインポートの成功はこの契約に合わないため、
  単一ソースの成功による保存、連結の拒否、実行時の失敗、通常版での固定を分けて検査した。
  文字列定数の宣言は `pub palette = "red"` とし、単体の `check` でも構文エラーになる
  空白のない例を修正した。

## 操作を重ねたときの照合

[照合スクリプト](2026-12-26-local-realms/sequence.py) は、一時プロジェクト内に
同じファイル名を持つ二つの原稿を含む 3 本を置く。9 つの安定版を順次登録し、
明示した 15 操作と固定シードで選んだ 35 操作を実行した。
版番号を整数の組で比較し、原稿と版指定をキーとして期待する版をメモリに記録した。
配布ファイルを読み、メタデータから独立にハッシュを計算した。
各操作の標準出力と終了の成否、ロック全体の内容を照合し、
読み取り専用の操作や失敗の後にはロックのバイト列も照合した。
キャッシュ有効・無効の各 50 操作が一致した。プレリリースの選択は
[CLI のテスト](../../crates/yu-core/tests/cli_realms/install.rs) と
[版選択の単体テスト](../../crates/yu-core/src/effect/nominal/syntax/realm/version.rs) で別に扱った。

## 再検査のコマンド

リポジトリのルートで実行した。作業用の Cargo 出力先と実行用キャッシュを分離した。
Linux のデバッグビルドで Cargo の同時ジョブ数を最大 3、テストの並列度を 2 に制限した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo test --locked -p yu-core --features syntax \
  --test script_modules \
  --test cli_input \
  --test cli_cps \
  --test editor \
  --test cli_test_runner \
  --test cli_realms \
  --test editor_members \
  --test script_imports \
  --test script_reexports \
  --test yumark_chapters --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --lib -- --test-threads=2 \
  syntax::realm:: syntax::script::cache:: \
  syntax::script::editor::session:: syntax::script::document::project::
cargo test --locked -p yu-core --features cps-experiment \
  --test cli_realms --test cli_cps --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf \
  --test cli_realms --test cli_pdf --no-fail-fast -- --test-threads=2
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo build --locked -p yulang-lsp -p yu-core --features yu-core/syntax --bin yulang-lsp --bin yulang
python3 -B tools/census/yulang_lsp.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp" \
  --cli "${CARGO_TARGET_DIR:-target}/debug/yulang"
python3 notes/verification/2026-12-26-local-realms/sequence.py \
  "${CARGO_TARGET_DIR:-target}/debug/yulang"
```

整形、依存関係の検査、ワークスペースの型検査、Playground の Wasm 検査が通った。
通常版の統合テストは 10 スイート 430 件、版選択、キャッシュ、編集、
原稿に関する単体テストは 19 件が通った。`cps-experiment` を有効にした
2 スイートは計 120 件、`syntax,pdf` を有効にした 2 スイートは計 39 件が通った。
フォントや動画の実行環境を要する既定で無効な 7 件は実行していない。
同じテストが複数の構成に含まれる。
仮想ファイル集合を与えた編集では、集合内の `realm/` は参照でき、
ホストの `local/` は参照できない。

通常版、単体、PDF、Wasm は `a50e2fbc37` に今回の変更を載せて検査した。
統計の変更を含む `255aab04dd` に載せ直し、整形、依存関係、ワークスペースの検査と
`cargo test --locked -p yu-core --features syntax --test cli_realms -- --test-threads=2`
の 35 件を再検査した。実験版、言語サーバーと以下の Lean の結果はこの時点のものである。
続く `fc35a6e513` で `std::mark::score` と PDF のテストが変更されたため、
整形、依存関係、ワークスペース、Wasm の検査と PDF 構成の 2 スイートを再検査した。
集計には再検査を重複して含めていない。

## 言語サーバーと CLI の照合

[stdio の確認スクリプト](../../tools/census/yulang_lsp.py) を `--cli` 付きで実行し、
一時プロジェクトの原稿を開いたまま、参照先と型の組を調べた。

```yulang
use local/theme/colors::palette v1.9
say: palette.first
```

1.9.12 は `pub palette: list int = [12]`、1.9.13 は `pub palette: array int = [13]` を公開する。
1.9.12 を固定して 1.9.13 を追加した。以下は `palette` の定義先、`first` のホバー、
ディスク上の原稿を通常実行した出力である。

| 操作 | 参照した版 | レシーバの型 | 実行結果 |
| --- | --- | --- | --- |
| 開く | 1.9.12 | `list int` | 実行せず |
| 未保存で `v1.9.13` に変更 | 1.9.13 | `array int` | `just 12` |
| 未保存の変更を戻す | 1.9.12 | `list int` | 実行せず |
| CLI の `lock --update` 後に保存通知を送る | 1.9.13 | `array int` | `just 13` |

各段階で診断がないこと、CLI による明示的な更新を除いてロックの内容が変わらないことを
照合した。別途、整数値を公開する 2 版でも `Client` で同じ編集を行い、未保存の間の
通常実行で、保存済みの検査結果の更新時刻が変わらないことも確認した。

同じ `Client` で、固定した `theme` 1.9.12 に含まれる未使用の `extra.yu` だけを変更した。
`check` と `run` は標準出力を出さず失敗した。原稿の保存通知を送ると、
言語サーバーは同じ `source hash mismatch` を診断して定義先を返さなかった。
元の内容を復元して保存通知を送ると、元の定義先が戻り、診断が消えた。
ロックのバイト列は変わらなかった。

既存のホバー検査には、`my xs = [1,2]; xs.first` に対して `Receiver: list int` という
期待値があった。これは配列の推論を導入する前の `b9a0161e38` に由来する。
変更前の `19b76ad2c2` を別の作業ツリーでビルドしたところ、ファイルを直接開く場合も
開いてから編集した場合も `Receiver: array int` が返った。
[§4b.1](../../spec/04b-arrays.md) に従い、`my ys: list int = xs` としても元の
`xs` は `array int` のままで、`ys` は `list int` であることを検査する形に改めた。
同じ二つの型を別の band から読み込んだ場合も型と定義先を確認した。
この修正では言語サーバーの表示を変更していない。

## Lean の検査範囲

`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
[Lean CI](../../.github/workflows/lean.yml) が指定する
`lake env lean --trust=0 --run` の実行例 24 件が通った。
監査では Yulang の 148,930 宣言と SpecExamples の 41 宣言が許可された公理の範囲に
収まった。今回の公開定理 11 件は個別の出力も確認した。
[RealmLocks](../../lean/Yulang/RealmLocks.lean) は公開表の参照、候補選択、
同じ版のハッシュ、更新の方向、空の記録の維持、成功・失敗時の一括更新を扱う。
異なる原稿への更新の可換性は、解決候補と各操作の成否を固定した場合の主張である。
版指定の解析、順位への変換、ファイル探索、ハッシュの計算、OS の排他と保存、
Rust の実装と核の対応はこの証明範囲に含めていない。

## 費用と未検査の範囲

通常のファイル実行は、入口の親から `realm.toml` を探し、プロジェクトの
`yulang.lock` を調べる。登録済みの版を読むとき、ハッシュの照合に必要な
読み出し量は選んだ配布物内の対象ファイルの合計サイズに比例する。
検査済みのプログラムを再利用するときもこの照合を行う。解決中の版一覧と
照合済みのソースは同じ解決器で共有する。キャッシュの照合に失敗して検査を
やり直す場合は、候補を作り直すため再度読み出すことがある。
書き込みの排他区間はロックの再読込から保存までであり、プログラムの実行中は
排他を保持しない。

今回は機能と互換性の検査で、速度の比較は行っていない。
OS ごとのファイルシステムの差、電源断を伴う復旧、すべての Rust テスト、
公式配布物の作成と各プラットフォームでの実行は検査していない。
