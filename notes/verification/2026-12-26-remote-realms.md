# 外部ライブラリの取得、固定、更新の検査

2026-12-26。[言語仕様 §2.7](../../spec/02-declarations.md) と
[配布元の設計](../design/2026-12-26-remote-realms.md) を対象とする。
[配布する側と利用する側の例](../../examples/realm-band-cache/remote.md) は
ネイティブ版の `yulang` を使う。

## 通信と版の選択

[テスト用の HTTPS サーバー](../../crates/yu-core/src/effect/nominal/syntax/realm/remote/resolve/tests/server.rs) は
ループバックの空きポートを使う。テストごとの証明書と接続許可をそのクライアントだけに渡し、
サーバーで要求のパスと順番を記録した。[解決器のテスト](../../crates/yu-core/src/effect/nominal/syntax/realm/remote/resolve/tests.rs) で次を確認した。

- 初回に `theme` の 1.9.12 と、その版が使う `ink` の 2.0.0 を取得した。
  1.9.13 を追加しても手元に固定版のある通常実行は通信しなかった。
  保存先を消した後の復元では、一覧を読み直さずにそれぞれの版の JSON を取得した。
  新版の取得だけではロックは変わらず、更新後は 1.9.13 を選び、不要になった `ink` の記録が消えた。
- 登録先を `sources/../installed` とし、まだ存在しない状態から、
  同じ band を `v1` と `v1.0` の 2 通りで読み込んだ。修正前は保存前後で参照先の
  パスの表記が変わり、2 回目が `MissingBand` になった。保存時に確定したパスで
  ソースを保持すると、一覧と配布ファイルの取得は各 1 回で、初回とオフラインの
  再実行がともに `42` を出力した。
- 1.9.12 が手元にないときのオフライン実行は出力前に失敗した。
  明示的な更新では手元の 1.9.13 を選び、1.9.11 への降格を拒否した。
- 静的一覧が 404 を返したときだけ Git に移った。500、転送、不正な一覧、
  指定範囲に候補がない場合、版の JSON の 404 では Git に問い合わせなかった。
  固定した版の内容が変わった場合は登録せず、元のロックを保った。
- Git の応答は一時リポジトリに対して `git upload-pack --stateless-rpc` で生成した。
  [Git のテスト](../../crates/yu-core/src/effect/nominal/syntax/realm/remote/git/tests.rs) では、
  軽量タグと注釈付きタグ、先頭の `v` の有無、同じ版を異なるコミットに付けた例、
  パケットの欠落とエラー応答を調べた。
- [固定した Git の版](../../crates/yu-core/src/effect/nominal/syntax/realm/remote/resolve/tests/git_restore.rs) は、
  元のコミットを別のブランチから取得できるようにして検査した。
  `v1.9.12` を別のコミットに付け直した場合、`1.9.12` と参照先が異なる場合、
  両方を消した場合の各回で、手元の版を消してから元の出力 `4` を再現した。
  元のコミットを含まない別の履歴に切り替えると、1.9.13 があっても復元は失敗し、
  ロックは変わらなかった。元のコミットがあっても、記録の内容ハッシュだけを変えると
  登録を拒否した。更新時には、新版 1.9.13 がある場合も固定版のタグの差し替えを検出した。

別のループバックサーバーでは、テスト用の認証局を追加せず、自己署名証明書を使った。
ネイティブ CLI の `run`、`lock`、`fetch` は `YULANG_PRIVATE_HOSTS` で接続先を
許可しても、TLS の証明書検査で止まった。どの操作も版とロックを保存しなかった。
許可したポートでの `check`、`test`、`wav`、オフラインの `fetch` と、
ポートの異なる許可を与えた `run`、許可なしの `lock` では接続がなかった。

公開 GitHub では `dtolnay/semver` の 1.0.28 を対象に `fetch` した。
タグ一覧と Git オブジェクトを取得して検査し、ルートに `realm.toml` がないため登録を拒否した。
取得したコードは実行していない。Yulang の配布物を取得して実行する成功例には
手元の HTTPS サーバーを使った。公開サイトへの作例のアップロードは行っていない。

## コマンドとエディター

- [CLI テスト](../../crates/yu-core/tests/cli_realms/remote.rs) で配布物の内容、
  既存の版の上書き拒否、オフライン時のエラー、`fetch` 時の未実行とロックの維持を確認した。
  一時ディレクトリで 4 プロセスから 3 版を同時に `realm pack` すると、重複した版の
  片方だけが失敗した。一覧に載った全版のハッシュと、成功した側のファイルの内容を照合した。
- 別の試験では、`realm install` と `realm pack` の出力からテスト用の外部版の保存先を作った。
  大文字を含むホストの `:0443` と小文字でポートを省いたホストを同じ配布元、
  `:8443` を異なる配布元として扱った。再公開と間接依存を含む原稿は初回実行と
  キャッシュを使った `run --lock` でともに `(12, 12, 22)` を出力した。
  間接依存に含まれる未使用のファイルを書き換えると、`run`、`check`、`fetch`、`lock` は
  ハッシュの不一致を報告し、ロックは変わらなかった。
- `yulang-lsp` で定義の移動先が 1.9.12 になることを確認した。
  未保存の変更で 1.9.13 を指定すると、その文書の定義の移動先だけが変わった。
  通常の CLI は 1.9.12 を使い、検査済みのキャッシュの更新時刻も変わらなかった。
  `lock --update` 後に保存を通知すると、両方で 1.9.13 になった。接続を許可した
  ループバックの未取得の配布元をエディターから参照したときにも、接続はなかった。
- Playground は配布用の設定で Wasm をビルドし、`wasm-bindgen --target web` の出力を
  Node.js で読み込んだ。GitHub とポートを指定した静的サイトを `analyze` と `run` に渡すと、
  どちらも配布元とネイティブ CLI での手順を返した。`fetch` の呼び出しは 0 回だった。
  同じインスタンスで原稿を `say: 21 * 2` に直すと `42` を出力した。
  Chromium 159 でも同じ 2 例を試した。ページと JS と Wasm を手元から供給し、
  配布元への要求がなく、診断の後も同じインスタンスで `42` が得られることを確認した。

## 構文と核

- `550f8261eb` の時点で §2.6 の例が構文の固定表から漏れていた。
  その行と §2.7 の例を加え、従来の 280 行はそのまま保った。
  `yu-syntax` のライブラリテストは 1,759 件成功、手動の性能測定 1 件は対象外。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  Lean CI の実行例 24 本を実施した。[RemoteRealms](../../lean/Yulang/RemoteRealms.lean) の
  12 件のうち 2 件は公理に依存せず、9 件は `propext` だけに依存する。
  `restoreGit_iff` は `propext` と `Quot.sound` に依存する。
  対象は検査済み経路の分割、通信と方式を選ぶ規則、固定内容の一致とロックの保存条件である。
  Rust 実装との対応、通信相手の真正性やファイルシステムの動作は証明の対象外である。

## 検査の入口

```sh
cargo test --locked -p yu-syntax --lib
cargo test --locked -p yu-core --features syntax --lib -- '::syntax::realm::' '::syntax::script::cache::'
cargo test --locked -p yu-core --features syntax --test cli_realms --test cli_input --test script_modules --test cli_test_runner --test cli_cps
cargo test --locked -p yu-core --features syntax,cps-experiment --test cli_realms --test cli_cps
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```

`1d6c9e714c` に変更を載せた時点で、構文の固定集合を再検査し、ライブラリの
解決とキャッシュの 16 件、通常版の 5 つのテスト対象で 319 件、実験版の 2 つの対象で
126 件が成功した。両構成に共通の例があるため、件数は合算していない。
上記の整形、依存グラフ、ワークスペース、Wasm の検査も成功した。
日英の構文リファレンスはそれぞれ `mdbook build` を実行し、生成した HTML で
`code.example.org:8443` から始まる経路の例を確認した。

その後、`3fd7c61035` に Git の固定コミットの復元までを載せて再検査した。
解決とキャッシュの 20 件、通常版の 321 件、実験版の 127 件が成功した。
登録先のパスに関する回帰テストを加えた後は、解決とキャッシュの 21 件が成功した。

### Linux のネイティブビルド

`3fd7c61035` に Git の固定コミットの復元までを載せた時点で、次を実行した。

```sh
cargo build --release --locked -j2 -p yu-core -p yulang-lsp -p yumark-app --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp --bin yumark-app
```

3 本のビルドに成功した。`yulang --help` と `-h` の一致、`web --help` と
`paper --help`、青と赤の 2 版の配布物、並行した `realm pack`、保存した版の
読み取り、改変の拒否と定義への移動を確認した。配布用アーカイブの作成、
ブラウザーでの表示、他の OS での実行はこの検査に含まない。
