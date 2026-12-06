# I-137：旧 Rust 監査を現行の統合ソースへ引き継げる範囲

2026-12-06、C668。Rust を新しく実行した報告ではない。

[監査が固定した統合版 1258475e](https://github.com/momota1029/yulang/tree/1258475ea30ce155b49846f96b4a588a854902c7)
と[現行の統合版 50004318](https://github.com/momota1029/yulang/tree/5000431825d0f1bb0aac32d4f765054f8a57eaa2)
の間の変更は監査成果と inbox の notes 13 パスのみ。全 crates tree、yu-syntax
tree、Cargo.lock、Cargo.toml、.cargo、rules、rustfmt.toml は同一。
C650 の entry 原本と C651 の七つの改変は、C661 の写しとすべて Git blob
が一致した。GitHub の固定 tree・原本読み戻しとローカル Git の両方で照合。

| 調べた内容 | 監査掲載の観測が留保するもの |
| --- | --- |
| entry、utf8-prefix、unselectable、extra-space | 末尾行で FieldTail と MlArgument があり、末尾側の回復が空。単一の直下 BindingStatement と厳密な三子の共通所有までは出力していない。 |
| line-comment と open-block-comment | 対応するコメントが末尾側へ干渉し、旧 probe の受理条件が成り立たない。前行のブロックコメントの所有を読む根拠になる。 |
| no-call と reserved-argument | 旧 probe の受理条件が成り立たない。reserved-argument について監査本文は Missing 1192 と 1196 を記録。回復 owner の今回の直接取得ではない。 |

[監査の Rust probe](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/notes/design/supervisor-audit-2026-12-06-c651/probes/Parser.rs)
は同じ入力を `scan_header` と空の外部環境で一度だけ parse する。末尾範囲の
field と argument は別々の descendant 検索で、親が同じことを確認しない。
この版の [full_parse.rs:244–267](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs#L244-L267)
では `structural_recoveries` は fallible API の失敗を空へ変えず、expect で
停止する。したがって、公表済みの成功を読む限り「取得不可を空と誤記した結果」
ではない。ただし古い probe の窓は末尾の LF を含み、owner で画した回復診断の
完全なリストも、C662 の比較器が要求する三範囲も保存していない。

このため、監査既報の八対照は**同一ソース・同一入力への既存の粗い Rust 証拠**
として使える。新しい native 実行、ツールチェーン再現、強い同一 root/三範囲の
観測、別の operator 環境や C662 追加対照への外挿はしない。
[既存の強い観測依頼](https://github.com/momota1029/yulang/blob/391f96239dcbe07cff9d917f42fc2f020031da3b/notes/questions/2026-12-06-i137-c662-parser-observation.md)
は引き続き必要。I-137 の最終命題は固定しない。
