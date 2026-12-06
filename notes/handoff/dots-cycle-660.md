# C660: source-level K2 and actual recursive value anchors

- Scheduled: 2026-12-05 23:30 UTC / 2026-12-06 08:30 JST.
- Actual start: 2026-12-05T23:28:30.826Z; seal: 2026-12-06T00:18:41.552Z; elapsed: 50 min 10 s.
- Integration ref: `1258475ea30ce155b49846f96b4a588a854902c7`;
  standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`;
  inbox `d29455b7cfb46f7da72760f718b66f3c3a536bd4`; latest integration and inbox re-read at seal; I-137 appended; no STOP.
- Prior C659 terminal `575f7939f8b1fed1212afd3a998f37fce0ec25fd` was
  complete. Publication only to `work/dots-main`; no spec, Rust,
  prior frozen declaration, or integration modification.
- I-134 continues to be active; it is **not frozen or counted** by this
  cycle. No language design question was decided or added.

## 確認できたこと

### K2: 実バイト列から最終結果まで

元の 567 バイトの entry は変更せず、直下の子の実装に
`where L('a, a = e)` を一行だけ加えた。新しい子は 71 バイト。
ここで使われるのは受け手から捕捉した通常の値 `'a` で、
行変数 `'r` ではない。元 producer を再利用し、小さな静的・
where・release 証明を合成することで、巨大な式の一括評価を避けた。

- `C660.unchanged_prelude`: この原本組について、先行 producer の読み出しは
  変更前と等しい。必要なロスターと呼出しは元ファイルの照合から得る。
- `C660.original_typed_k2`: この原本組・元の呼出し位置について、
  独立した型付き選出関係を満たす実際の証拠が存在し、判定は K2。
  候補・循環する受け手・辞書は外から渡していない。
- `C660.original_joint_k2_certificate660`: 同じ原本の callable scope で
  先行 release と元の行グラフは残り、辞書は出ない。循環する where を持つ
  可視 head 自身が、その元の head と行変数の物理 receipt を持つ。
- `C660.archived_and_inserted_where_have_same_release_bytes660`: 変更の前後で
  先行 producer は同一。保存する二つの型と二つの本体は、元ファイルを
  含む四つの出典窓とも完全に一致する。
- 実行対照は、where 行を削ると同じ行グラフのまま旧 ready に戻ること、
  互いの判定・辞書の流用が拒否されること、子の可視性を変えても読み込んだ
  行の証拠は残ること、外側の record の名前だけ変えると捕捉と K2 がなくなる
  ことを確認した。元の effect 行を where の通常変数に流用する対照も
  受理されず、callback を純粋にして効果下限を空にしても、第一位置の K2 は残る。

### 読み込み済み・可視・判定の区別

- `C660.checked_ordinary_visibility_ledger660`: 任意の受理済み通常判定で、
  全ロスターの物理 receipt は元で読み込んだ順。元の可視性で絞ると
  選出に入る列と一致する。非公開 head も元の receipt は持つが、候補列には入らない。
- `C660.admitted_graph_iff_typed_result660`／`C660.checked_rows_equiv_raw_original660`:
  任意の受理済み報告に正しい行グラフが添付されるのは型付き通常判定の場合に限る。
  同じ原本から生の行グラフを読めても、上段の結果や元の静的診断には添えない。

- `C660.checked_loaded_where_arguments_are_not_row_binders660`: 任意の受理済み
  通常判定で、公開・非公開を含むすべての読み込み済み where 節について、
  その行 binder は通常の値引数に現れない。元の bytes からの独立な where 窓を使う。

- `C660.different_ordinary_results_cannot_be_borrowed660`: 二つの原本の
  受理済み通常判定が異なるなら、相手の原本は完全な報告を受理しない。
  行グラフが一致しても、選出や辞書を流用する根拠にはならない。
  `C660.archived_and_inserted_where_reject_borrowed_reports660` を元の二組に
  当てはめ、同一の物理行グラフにもかかわらず相互の完全報告を拒否することを
  Lean の核で確認した。この対照は実行でも再現した。

- `C660.checked_ready_does_not_replace_unready660`: 任意の二つの認証済み報告で
  一方だけに ready 辞書があるなら、互いに交換できない。旧原本二組の
  実行対照では、関連出力が欠けても同じ head の選出・行グラフ・release は
  保持されるが、辞書を借りると拒否される。

### 第一通常値: 任意に同じ値を割り当てるのではない

- `C660.independent_prelude_back_edge660`: 任意の元ファイルと出現の
  独立な先行 producer 証拠について、解決したグラフに、元フィールドの
  ラベルを持つ実際の自己辺がある。
- `C660.matching_capture_recovers_regular_view660`: その辺・同じ外側
  record ラベル・一変数の元パターンを持つ断片で、実値の読みと需要側の
  位置 [0] の捕捉から、同じ guarded regular record を生成する。
- `C660.regular_record_label_not_equivalent660`: ラベルキーが違う二つの
  外側 record は、内部の循環の展開にかかわらず有限深さ 0 で区別できる。
  C590 のラベルキー自体の単射性と Unit 上の幅の議論を新成果とはしない。
- `C660.ready_actual_record_anchors660`／`C660.concrete_original_models660`:
  元の 567 バイトの ready 正例の両窓で実際に同じ再帰値を構成。
  その解釈を固定したとき、指定の実引数行での共同解の存在条件は
  ちょうど `E` を含むこと。読めなかったときの既定値は両窓とも使っていない。
- `C660.demand_record_view_exact660`: 任意の指定グラフ・値形状・head・提出値で、
  限定した実行版の需要読取りと、独立な matching record capture の条件は同値。

[設計、原本、再現手順](../design/i134-c660/README.md)

- `C660.ready_record_field_comes_from_original_match660`／
  `C660.checked_record_model_exists_exactly_above_seed660`: 任意の受理済み
  ready 通常判定で、一つの record を読む受け手と一変数を捕捉する
  record head という元の形があるなら、選出を使って両方のラベルの
  一致を復元できる。両窓の具体的な再帰値を固定したとき、
  共同解の存在条件は指定した実引数行が元の効果下限を含むこと。

## Verification

- Lean official 4.35.0, `-j 1 --trust=0 -DwarningAsError=true`.
  Latest complete focus pack `36b1610fcf51f91cd7b2963fb350d422173e3d48`
  was rematerialized from GitHub and replayed exit 0 in a fresh focused
  object directory, including the canonical library, strict audit and
  the original K2, capture, readiness and release-window applications.
  The combined strict audit covers 56 distinct C660 declarations (standard axioms only); the final focused run passed all nine runtime cases.
- Whole-scope one-step K2 computation previously did not finish.
  Split source, candidate, static roster, producer and final modules
  are the evidence here, not a claim of whole-pipeline compiler parity.
- [Diff-only check](dots-cycle-660-verify-lean-no-build.txt) passed
  for the exact canonical payload against the preceding C659 Lean
  tree (no whole Lake build or full Audit root evaluation).
- Cloud environment disconnected during later experimental checks;
  published artifacts and finished Lean logs were intact. Reconstructed the focused closure from the persistent verified
  base and the published split C656/C657/C659 sources, then reran
  the whole C660 focus pack. An earlier concurrent validation and a
  larger unsplit contrast proof were killed; the exact split proof
  and sequential focused rerun passed. No output from the killed
  experiments was published as a proof.
- [Focused test and audit log](dots-cycle-660-focused-replay.txt).
  No Rust, Yulang2 integration, arbitrary pattern completeness, or
  independent second-person review. Quota: 不明。

## I-137 監査への着手（周の途中で発効）

統合枝は途中で `5000431825d0f1bb0aac32d4f765054f8a57eaa2` に進み、
inbox `e71ce35adfc49da94e4ee878afe78d43a328586c` に I-137 が追加された。
I-134 の固定前調査は継続可、最終固定の前に I-137 を扱う。
C651 の README を input-only の量化と二つの固定リンクについて訂正し、
旧命題・証明・仕様は変更していない。

[監査の受付・guard の切り分け](../design/i137-c660/README.md)。
監督の exact Lean 対照を C651 公開版で再現した（実行対照17、加えて公理確認）。
前行の開いた block comment 内と `if else` 引数で旧判定が誤受理し、
空白追加は旧正準範囲外になる。Rust parser 自体はこのサイクルでは未実行。
これは旧固定の「切り出した正準行」関係への反例ではない。
元の窓とコメント内の窓の57バイトが一致することを Lean 実行で再現。
窓が等しければ、窓だけを入力とするどの分類器も両者を区別できないことを、
公理なしで Lean の核が確認した。受付ファイル4点は
公開先の `c3b3b756f4e054e18dd53ca6a5e39b3c5853663e` から読み戻し、
同じ実行と核の検証が再度通った。
次周用の同一座標対照も確認した。コメント例の直前行末 ` /*` を
同じ長さの ` //` に置き換えると、ファイル全長1206、窓 `[1148,1205)`
とその57バイトがすべて不変になる。これは位置や全長を添えるだけでは
開始状態の証拠にならないというテスト候補で、今回 Rust での受理は未確認。
次の判定の参照先も、今回読み直した統合版に固定した。
[仕様の字句節](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/spec/01-lexical.md#L16)
だけでなく、同じ版の `lexical/trivia.rs`・`opaque_region.rs`・
`yumark.rs` の分担を参照する。特に普通のコメントと fence 内の切替を
同じ数え上げとみなさない。構文側は、監督対照で別々に数えた
`FieldTail` と `MlArgument` を、修正命題では**同一の呼出し**に結び付ける。
回復射影の失敗を「回復なし」とは扱わず、空の回復点も境界で落とさない。
`if else` の排除は、[仕様 §3.6](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/spec/03-expressions.md#L198-L212)
の正しい条件式構文を全体として禁止する変更ではない。
この切り分けは提案で、I-137 の修正入口・parser 全整合・固定命題は
未完成。周回数も未開始。

## Remaining

Work on the I-137 lexical-prefix and recovery-free occurrence relation
before freezing I-134. Do not broaden the bounded I-134 fragment or start the freeze count
until the complete guard inventory is reviewed. In particular retain
explicit exclusions for unsupported upper fallback, arbitrary nominal
or list interpretations, and source sequences of multiple operations
that have not separately been certified. No original requirement was
replaced by a prepared candidate or inferred language rule.
