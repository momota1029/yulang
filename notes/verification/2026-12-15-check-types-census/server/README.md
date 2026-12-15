# モックサーバーの継続と応答

Y3 `681adce82`、型の基準 `301c0cfdf`、Y2 `a58eefc31`。
[前回](../standard/README.md)と同じ入力を[手順](../../../../tools/census/runs.md)に沿って測った。
公開サイトには変更を加えていない。

## Y2 runtime

[原本別の記録](demo.csv)には別枠の playground 11 本も含む。128 本のうち型検査は
110 本、正常例の実行は 99 本（77.34%）。原文 64/91、一時ファイル展開 25/27、
移植 10/10 の合計で、各原本を一度だけ数えた。

- 正常例は 99/101。80 本は標準出力が完全に一致し、[差のある 19 本](stdout.csv)は前回と同じ。
  残る 2 本は `config_parse_basic.yu` の `.sections` と `parser_pattern_case.yu` の入れ子の capture。
- 負例で指定の診断を確認できたのは 17/27。失敗しただけのものは含めない。
  未一致は method 関連 5 本、レコード射影 2 本、パターン不一致、
  テスト出力、未処理の nondet。正常実行数には負例を含めない。
- [Y2 の契約](https://github.com/momota1029/yulang/blob/a58eefc31/tests/yulang/cases.toml)
  で `mock-server` を指定する 4 本がすべて原文で成功した。
  `server_serve_echo_mock_server`、`server_unscoped_serve_echo_mock_server`、
  `server_unscoped_listen_accept_echo_mock_server` の根は `["first", "second"]`。
  `server_double_respond_typed_failure` は 4 回の応答を試み、
  各枝で 2 回目が `net_err::closed` になり、根は `["typed:first", "typed:second"]`。
  いずれも標準出力が一致した。

## 固定 610 件と速度

[実行と診断](execution.csv)および[処理区間別の推論時間](timing.csv)。
前回の 269 件の公開型はすべて一致した。今回の 4 本の原文と整形版が加わり、
型検査 277 件、実行 259 件。型検査で止まった 333 件のうち Unknown 132 件、
Unsupported 78 件、InconsistentTypes 57 件、Syntax 45 件。
実行失敗 18 件には意図したホスト拒否を含む。展開や移植をしない Y2 runtime の
原文は型検査 73/128、実行 65/128。Y2 examples は型検査 22/34、実行 21/34。
現行の examples は 41/41。

型の基準版と双方で公開型が確定した 193 件で、CPU 19 に固定して交互に測った
推論時間の中央値の合計は基準版 53.63 ms、今回 58.00 ms。
ほかに 10 件は `…` が具体化、3 件は承認済みの `derives` と `from` の診断、
74 件は新たに型検査に成功した。

Y2 は前回と同じ計測結果を使った。固定入力で双方が実行できた 234 件、
デモで比較できた 97 本は、それぞれ推論と実行の計測区間で Y3 の方が短かった。
サーバー 4 本の Y3 の推論は 6.54–7.63 ms、実行は 19–31 µs。
Y2 の `build_poly` は 121–137 ms、実行は 888–1,200 µs。
Y2 の固定入力 257 件は 8 秒で打ち切った。推論以外を含む Y2 の `build_poly`、
実行区間、並列度の違いがあり、同条件の速度保証は未達。

## 証明と検証

[統合モデル](../../../../lean/Yulang/UnifiedInference.lean)で
`serverEcho_exact` と `serverDouble_exact` は生の操作の必要十分な行を、
`serverUnwrap_exact` は応答を取り出す関数の潜在行も含めて示す。
`serverEcho_roots` と `serverDouble_roots` は、同じ継続を再開し、
互いに異なる未使用のスロットに 1 回ずつ出力することを示す。
[仮定と範囲](../../../design/2026-12-15-unified-inference.md)にあるとおり
listen 成功後のモデルで、イベントの順序、応答の取り出しなどを仮定する。
ソース変換、イベント配送、タグ復号、最終的な文字列化は未証明。
[構文による調査](../../../../tools/census/lean_features.md)では 45 件は構文診断、
565 件は未対応部分あり。実装は有限のモックで、実際のソケットは開かない。

- `lean --trust=0 -DwarningAsError=true` で統合モデル、Yulang、Audit を検査。
  統合モデルの 44 項目は `propext` と `Quot.sound` のみ。
  全体の監査には既存の `Classical.choice` 依存があり、`sorryAx` はなかった。
- yu-core と yu-playground の全機能のライブラリ・テスト 1,334 件が成功。
  fmt、依存グラフ、workspace check、対象の Clippy、集計器 12 件、
  Wasm 11 例、ローカル Chromium 26 例と中断・再実行などを検査した。

[次回の集計と正常例 101 本の実行](../parser/README.md)
