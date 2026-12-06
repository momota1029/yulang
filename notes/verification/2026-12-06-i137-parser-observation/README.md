# I-137 C662 Rust パーサー実測（2026-12-06）

対象は `integration/m1-final` の `5000431825d0f1bb0aac32d4f765054f8a57eaa2`。依頼、比較器、原本は `origin/work/dots-main` の `231a026a4ba78ea969edc2391d2ec9203147ac87` から取得した。C661 の14件と C662 の7件は、manifest が指定するパスで Git blob SHA-1 が一致し、全件で UTF-8 と末尾 LF を確認した。比較器同梱の `prior-fixtures.sha` は C661 manifest とバイト単位で一致した。[fixtures.sha256](fixtures.sha256) は照合した原本21件と補助入力2件の生バイトの SHA-256 を記録する。

以下の範囲はすべてファイル先頭からの半開バイト範囲。`root[n]` は `Root` の直下のノードだけを数える0始まりの添字。物理行の範囲から末尾 LF を除き、長さ0の回復は両端を含めて接触を判定した。

## 1. 原本の最終行

三つの範囲がある行では、一つの `Root → BindingStatement → BindingBody → OperatorChain` の直下ノードが順に `ParenthesizedExpression`（receiver）、`FieldTail`、`MlArgument`。全7件の `MlArgument` は `OperatorChain → ParenthesizedExpression` を持ち、その括弧式の範囲は引数全体と一致した。

| 入力 | root | receiver | FieldTail | MlArgument | 引数内部・構造回復 |
| --- | --- | --- | --- | --- | --- | --- |
| `entry.yu` | 21 | 1157..1180 | 1180..1187 | 1188..1202 | `cobalt::blue`、0件 |
| `no-call.yu` | 21 | — | — | — | 本体は `IdentifierExpression` の `true` 1157..1161、0件 |
| `utf8-prefix.yu` | 21 | 1160..1183 | 1183..1190 | 1191..1205 | `cobalt::blue`、0件 |
| `unselectable.yu` | 21 | 1157..1180 | 1180..1196 | 1197..1211 | `cobalt::blue`、0件 |
| `extra-space.yu` | 21 | 1158..1181 | 1181..1188 | 1189..1203 | `cobalt::blue`、0件 |
| `line-comment.yu` | — | — | — | — | 直下トークン `LineComment` 1145..1205、0件 |
| `open-block-comment.yu` | — | — | — | — | 直下トークン `BlockComment` 1145..1206 が末尾 LF まで含む。構造回復0件 |
| `reserved-argument.yu` | 21 | 1157..1180 | 1180..1187 | 1188..1197 | `IfExpression`、下記の2件 |
| `field-entry.yu` | 21 | 1157..1185 | 1185..1192 | 1193..1208 | `wind` に内側の `MlArgument` 1199..1207（`released`）、0件 |
| `companion-entry.yu` | 22 | 1230..1259 | 1259..1266 | 1267..1290 | `BracedStatementBlockExpression` 1268..1289（`{slot: wind released}`）、0件 |

`cobalt::blue` の内側の鎖は `IdentifierExpression` と `PathTail`。予約語引数では `IfKw` 1189..1191 と `ElseKw` 1192..1196 を読み、`IfArm → Condition → OperatorChain` に `Missing` 1192..1192、`ElseArm` に `Missing` 1196..1196 を置いた。回復の ordinal は順に0、1で、ともに `direct_root_ordinal = Some(21)`。物理行 1145..1197 の内部にあり、行の端点に一致する長さ0の回復はなかった。

## 2. ヘッダーと演算子

| 対照 | 先行ヘッダー | ローカル演算子宣言数 | effective `+` | CST・回復 |
| --- | --- | --- | --- | --- |
| 元の `entry.yu` | 0..0 | 0 | なし | 回復0件 |
| `early-operator.yu` | 0..43 | 1 | あり | `root[0]` が `OperatorHeader` 0..27、回復0件 |
| `late-operator.yu` | 0..0 | 0 | なし | `root[2]` に `OperatorHeader` 25..52、回復0件 |
| `comment-modifier.yu`（`pub /*gap*/ infix`） | 0..51 | 1 | あり | `root[0]` が `OperatorHeader` 0..35、回復0件 |
| 元の `entry.yu` に外部ヘッダーを注入 | 0..0 | 0 | あり | 原本の最終束縛の三範囲と ordinal は同じ。回復0件 |

全行で `HeaderStop::FirstNonHeader`、import 数0。先頭版と後置版の宣言は同一で、後置版では根の二つの `mod` に続く。外部対照は比較器と同様に `SyntaxEnvironment::from_imported_headers` に一つのヘッダーを渡した。

## 3. 固定ドットの `.if`、通常引数、先行 suffix

| 対照 | 同じ束縛の CST | 構造回復 |
| --- | --- | --- |
| `field-if.yu` | `root[21]`。受け手 1157..1180、`FieldTail` 1180..1183、`MlArgument` 1184..1198。`Dot` 1180..1181 の後ろの `if` は `Identifier` 1181..1183 | 0件 |
| `field-if-with-reserved-argument.yu` | `root[21]`。受け手と field は同じ。括弧引数 1184..1193 内の `IfExpression` に `IfKw` 1185..1187、`ElseKw` 1188..1192 | `Missing` 1188..1188（条件）と 1192..1192（else）。両方とも `root[21]` |
| `early-render-suffix.yu` | ヘッダー 0..34、宣言1件、effective `render` あり。`root[23]` の鎖の直下は受け手 1191..1214、`FieldTail` 1214..1215（ドットのみ）、`SuffixOperatorUse` 1215..1221（`Operator "render"`）、`MlArgument` 1222..1236 | `FieldTail` に `Missing` 1215..1215、`root[23]` |

予約語引数と suffix の回復はいずれも物理行の内部。いずれも同じ `direct_root_ordinal` を持つ。suffix 対照では鎖直下に追加の `SuffixOperatorUse` があるため、比較器の三ノード照合は `None`。

## 4. 一行の二束縛と UTF-8 文字列

| 対照 | CST と物理バイト | 比較器・構造回復 |
| --- | --- | --- |
| `distinct-owners.yu` | `root[21]` の `answer` 1145..1187 は、直下の鎖に受け手 1157..1180 と `FieldTail` 1180..1187 を持つ。受け手内部には `MlArgument` 1170..1178 もある。根の `Semicolon` 1187..1188 を挟み、`root[22]` の `decoy` 1189..1219 は別の鎖に `wind` と `MlArgument` 1205..1219 を持つ | 旧い行内存在判定は `true`。両束縛とも受け手・field・引数の直下三兄弟を持たず、同一束縛の照合は `None`。回復0件 |
| `quoted-punctuation.yu` | `StringText` 1174..1185 の `場 ). 🌸` に ` ). ` 1177..1181 が収まる。実際の閉じ括弧は `RParen` 1187..1188、ドットは 1188..1189 | `root[21]` の三範囲は 1157..1188、1188..1195、1196..1211。回復0件 |

二束縛の元の比較器は子孫全体から種類と行内の開始位置を調べる。したがって `true` には `decoy` の引数と `answer` の field の組も、`answer` 内で深さが異なる組も含まれる。

## 実行記録

- 指定リビジョンを detached worktree に展開し、別の作業領域の `git archive` から比較器と原本を取得した。比較器の相対配置を保持したので `run.sh` と `Owner662.rs` の変更は不要だった。実行時に `PATH` の先頭へ `$HOME/.cargo/bin` を置き、`TMPDIR` を作業領域に設定した。[rustc -Vv](rustc-Vv.txt)、[checked revision](revision.txt)。
- `bash "$harness/run.sh" "$parser" "$old" "$scratch/comparator"` は、照合済みのレジストリ依存22件を確認した後、`rust-lld` が出力ファイルを開けず101で終了した。この試行では実行ファイルは起動していない。[初回ログ](logs/harness.stderr)
- `RUSTFLAGS="-C link-arg=-fuse-ld=bfd"` を追加し、出力先を未使用の `"$scratch/retry"` に変えて同じスクリプトを再実行した。オフラインのロック済みビルドと全アサーションが通り、終了コードは0。ビルドと実行を別々に記録するため、再試行で作った一時パッケージに対し `cargo build --locked --offline --manifest-path "$scratch/retry/Cargo.toml" --bin source-owner-c662` を実行し、`"$scratch/retry/target/debug/source-owner-c662" "$old" "$extra"` を直接実行した。どちらも0。[再試行](logs/retry.stdout)、[ビルド](logs/build.exit)、[実行](logs/run.stdout)
- 補助観察は [cst-probe.rs](cst-probe.rs) を一時パッケージの `src/bin/cst-probe.rs` に置いて実施した。`include!("../main.rs")` で元の比較器を読み、同じ所有者判定を使って根の直下ノード、最終行に接する木のトークン、回復射影を出力する。初回ビルドでは型名 `SyntaxElement` が公開されておらず101。補助観察側だけをアクセサ経由に修正し、同じ `cargo build` コマンドで `--bin cst-probe` を指定して0、`"$scratch/retry/target/debug/cst-probe" "$old" "$extra" "$scratch/variants"` も0だった。回復射影は19件すべて成功し、物理行の始点または終点に一致する長さ0の回復は観測されなかった。[CST 全出力](logs/cst-run.stdout)
- [先行 suffix 入力](variants/early-render-suffix.yu) は監査済み `entry.yu` の先頭へ、比較器が生成する `pub suffix (render) 70 = \x -> x` と空行を加えた。[外部ヘッダー入力](variants/external-plus-header.yu) は比較器内の文字列とバイト単位で同じで、末尾 LF はない。外部対照で解析する本体は原本の `entry.yu`。
- ビルド・実行の標準出力、標準エラーと終了コードは `logs/` に入力と対応する名前で保存した。4点はすべて観測できた。manifest のうち `1-my-extra.yu`、`clean.yu`、`companion-winner.yu`、`winner.yu` はハッシュ照合のみ。型推論、実行時の評価、プロジェクトローダー経由の import は今回の観察範囲外。
