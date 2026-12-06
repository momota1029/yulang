# I-137 固定前の照合表と、実パーサーが残す一つの境界

C668 の局所結果は I-137 最終命題の固定を意味しない。従来の凍結済み C651 の
命題と証明を編集していない。旧 receiver/引数 reader が不正な原本を診断・提出の
両方で通すのは、独立な実構文を要求した強い命題の反例であり、正準の孤立行を
読んだ旧関係だけの定理を否定しない。C651 README の最初の局所全称と二つの
リンクは、開始済みの版で訂正されているため重ねて編集しなかった。

| 実行側で比較するもの | 独立に残す条件 | C668 の証拠と未確認 |
| --- | --- | --- |
| 元の一意 path・元バイト | 照合する path に一致する原本がちょうど一つある | `BundleGate668`。別 path のバイトはこの局所層で未読。旧 pack と静的走査の不変性をここから結論しない。 |
| 既存の字句 pack の path / 論理 ordinal | 元の照会で指した site が元の末尾半開 byte 窓と同じ | `OccurrenceBridge668`。既存 pack 自体の取り込みはまだ。論理 ordinal は CST の root の node-only ordinal ではない。 |
| UTF-8 と外側の Lex 状態 | 元 prefix の root 状態、実 byte から計算した引用・コメントの場所 | `MultiLiteral668` と `OpaqueTape668`。一行の限定モデル。閉じない block、行コメント、未扱いの引用形式は拒否。文書コメント・完全な lexer と同値とは言わない。 |
| 入力上の唯一の equals/opener と `).` | 本物の物理候補が同一 original 上の適切な 3 窓を持つ | `TapePlan668`。equals 後の横空白を計算、引用と閉じた入れ子コメント内から目印を借りない。完全な grammar は読まない。 |
| 同じ parse の owner と回復 | 本番 tree の一 root 子からの receiver・FieldTail・MlArgument、同一 tree からの既知の回復 | `HeldCapture668` では brand の同一を検査するモデル。Rust での実取得は未実行。path・bytes・revision・operator key が同じでも brand は別になりうる。 |
| `if else` 引数の二位置 | 同一 parse による実 Missing を採集し、重なりや owner を判定 | `IfElseTape668` は原本から実座標 1192/1196 の**予測**を作る。予測を観測の代わりに使わない。 |
| 旧静的 packet と正常 packet | 故障自体は従来の読み込んだ静的 roster に由来。正常は変更なし | `StaticGate668`、`SourceGate668` で境界モデルを検証。本物の C650/C651 入出力の接続、原本診断/提出の両実行入口、このステップの独立査読は未実施。 |

今残す命題の名前は準備用の `AcquisitionContract`。元ファイル群と呼び出し位置
だけで独立な `occurs` を定義し、実際に `fetch` が取得した一個の取得物が
同じ path・同じ original bytes・同じ末尾 site の所有と既知の recovery を証言する
ことと、両方向で一致させる。取得物は原本から導出し、呼び出す側から付け足さない。
通常・静的診断を分ける合成は `source_gate_diagnostic_exact_under_acquisition` で
この契約を明示的に仮定して確認済み。契約の実装・証明は未完なので、I-137 の
元入力だけの最終定理に数えない。

実パーサー取得の最短形は、同じ `&ParsedFile` から `source_root` の直接 node を
一度列挙し、合致した唯一の子の `owns_source_key` と三範囲を確かめる。続けて同じ
値から `try_structural_recoveries` を採集する。収集失敗は不明。serialize した
数値 revision / fingerprint を別処理で比べて同一 parse と代用しない。
[key の実装](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs#L111-L185)
では key は parse の Arc と green allocation と byte start を含む。別 sibling
が零幅で同じ key を持つ既存対照があるので、本ステップの owner は列挙位置も残す。

次の最短二本は、(1) 既存の exact comparator で強い owner・三窓と回復を取得、
(2) 実取得の入出力と独立な字句・文法断片を上の契約に接続。その後に初めて
C650 の正常経路と静的診断/提出の両方向を新しい別名にする。
