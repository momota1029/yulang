# I-111 S1 の準備: CST と独立な元位置をどう照合するか

これは read-only 再生メモ。新しい S1 固定命題・Lean の lowering・Rust parser の変更ではない。I-112 の修理後、次の周で S1 に入るときに使う。

[正本の新 parser による C570 の元四本](dots-cycle-572-parser-replay.md)を、実 `ParsedFile::source_root`／`SourceNode::children` でもう一度歩いた。byte 範囲が UTF-8 の境界であること、直接の親、`owns_source_key`、元 byte slice と node の再文字列化、文と文の間が LF のみであることを assert。元 bytes が全く同じでも、別にパースした node key は元 Parser の owned key ではない。同じ parse を clone したものは元 node key と一致する。これは既存 API で実測した出所の境界であり、byte 位置を渡すだけで著者由来にする操作ではない。

| 入力 | 独立な top-level statement 数 | (registry ordinal, source statement ordinal) | literal where (registry, statement, span) |
|---|---:|---|---|
| seed / Keep / rec-where 元3本 | 11 | (0,3), (1,4), (2,6), (3,8) | (2,6,269..287) |
| seed ＋ 同じ head の別実 impl | 12 | (0,3), (1,4), (2,5), (3,7), (4,9) | (3,7,323..341) |
| 補助: seed の文字列 RHS を `"束ねる⛄"` に交換 | 11 | (0,3), (1,4), (2,6), (3,8) | (2,6,269..287) |

補助の UTF-8 ファイルは 481 → 489 bytes。statement/registry 順は変わらず、置換以降の spans は byte 差分 8 だけ移動する。C570 元ファイルそのものとは数えない。曖昧対照では同一 `ShowAtom seed` head が両方残り、元 body node は別 key。各実 impl の where は同じ block の直下、RHS は同じ impl の member 内。選出・可視候補の filter をこの読みに先行させていない。実 `parse_file` を呼ぶ隔離 harness の `cargo run --locked --offline -p yu-syntax --example dots_scope_inventory_572 -- <元4 files>` は exit 0。

## S1 固定前に保持する区別

- C570 の独立 `File.text` / `Located Statement` と Rust の owned CST を同一視しない。Rust 側はこの5本の照合、Lean 側は既存 `SyntaxScope` を量化した元 data の round-trip が別々。Rust の成功は Lean の caller 前提にしない。
- statement の `zipIdx` の source key と、impl だけを数える registry ordinal を別欄にし、元の一覧から全候補を復元。たとえば曖昧対照で ShowPack の ordinal は元の 2 から 3、statement は 6 から 7。辞書 id をフィルタ後の行番号にしない。
- C570 の rec/call の Span は **中の `OperatorChain`** の開始（例 428/456）で、Rust `BindingBody` の先頭空白（427/455）とは違う。enum/role/impl/where の owner と kind、および role member の signature、各 literal RHS／rec／call の exact bytes を別途照合する。CST の node 所有権、独立文法の元イベントの owner、source lowering の typed authored authority は三段。最終段の証拠を位置だけで作らない。
- K2 については `BracedStatementBlockExpression` に `ColonApplicationTail` があるという構文の確認に限る。S2 の片向きの制約と観測 head は未証明。複数 where、inline where、出力、Unicode 識別子一般へ対象を広げない。

補助の UTF-8 例と元の曖昧対照について、C570 の独立 grammar に同じ全文と byte spans を手で与える小照合も、Lean 4.35.0 `--trust=0 -DwarningAsError=true` で終了0。両方とも既存 `SyntaxScope` と実 `CallAt` を満たす。UTF-8 例の独立正選出は元の seed と同じ。曖昧対照の ShowAtom の二つの seed 候補は元 registry 0,2、全 registry の元文番号は [3,4,5,7,9]。これは **S1 の正規形の前提に実際に入る**ことの preflight で、生成する tape の定理や曖昧性の実装ではない。
