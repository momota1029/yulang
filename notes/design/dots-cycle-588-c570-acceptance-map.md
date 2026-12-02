# C588 | I-111 案1の受入照合: C570 の A とその外側

固定された lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Goal570.lean の
SurfaceNoFalseRejectionA570 を変更していない。新しい結論は
unchanged_surface_no_false_rejection_A_holds。Lean の通常の定理であり、
元命題の実行的証人は surfaceRunner588。

| 元設計 | 同じ元 source に載る証拠 | 外から渡さないもの／境界 |
| --- | --- | --- |
| S1: located text と元イベント | Emit574.executable_tape_has_every_original_field と Source576.fileFromTape_exact。全 source 行と UTF-8 byte を持つ canonical Tape を lower の中で生成。 | caller tape、手渡しの式同一性は不要。Rust から任意 bytes を File に変換する全域の同値ではない。 |
| S2: 原関係と raw 型情報 | Lower576.lower の ExactPrefix と Lower578.exact_lower_of_source。唯一の source method は exactOccurrence.uniqueRootRole で照合。raw receiver と item の番地を保持。 | 手渡し TypedPrefix、適合モデル、先に決まった head は不要。生 RHS の片方向制約を等式にしない。 |
| S3: 独立した実宣言／同じ FullProblem | ExactStage、every_written_stage_entry_is_certified、RawHandoff578.old_source_context_after_unique_written_root。common_lowered_packet_has_original_root_and_context と両 branch の Packet 等式。 | 候補表、prechecked declaration、別の FullProblem を入れない。この通常・空出力の足場は C561 の一般的な dynamic ledger ではない。 |
| S4: enum 全候補・実子・元 body | actual_written_enum_routes_exactly・actual_enum_stage_produces_independent_report_and_wire・made_enum_wire_reads_original_selected_problem。親は ordinal + source で読み、子の元 where byte・順序つき候補は一致／不一致を含める。 | 指定された winner、元 body の位置証明や selected wire は不要。重複親／重複子は別々に残る。 |
| S4: 再帰・別の K2 control | 既存 actual_written_root_routes_exactly と made_recursive_positive_packet_reads_its_original_source。既存 solved route は I-114 の正則型の後で実 where を読み、元の Keep は不要な payload を観測しない。 | 新しい raw 逆辺、ambient path、決めていない K2 規則は使わない。K2 を含む全診断の完全性は新しい checker の結論ではない。 |
| S5: 同一 lower・exact File gate | authored_file_gate_is_independent_source_sound、authored_file_gate_has_every_independent_positive_dictionary、actual_surface_runner_source_sound、unchanged_surface_no_false_rejection_A_holds。checkOriginalFile588 は Packet も内側で作る。 | Scope、実 CallAt と独立な正の辞書から A を得る。最終命題に method 一意、型付き表、成功フラグを足さない。旧 legacy arm は定義のまま。 |

## 実在性と縦の対照

- seed と再帰 Keep: C570 の I-112 用 seed_uses_exact_fixed_target と capture_uses_exact_fixed_target に完成した定理をそのまま適用した。さらに同じ executable runner で正の受理を再生。where-free の enum Keep も正で、再帰 Keep の wire を移植すると偽。
- ambiguity: 子が二つ同じ head の場合、親が二つで子 path が一致する場合、二つの別 role が同じ method を書く場合を区別した。最初の二つは raw Packet を維持する。最後は一意の旧 root を作らない。
- 既存再帰 ShowPack: 元の Tape は下がる。旧正則解 route の実 where / K2 は非空。普通の source arm が受理する契約はない。この false を独立したあらゆる言語診断の実装と混同しない。
- 出力なしの意味: raw 情報が存在し、子 where も存在し得るが、関連出力を書いたり steps を供給したりはしない。source wire の実受理では rawAddresses が同じ FullProblem の全 raw ordinal に一致。単に範囲内の値のリストを受け入れるわけではない。

## 過大な読みを避ける

元の A は独立な正の辞書に canonical report/wire が存在することと、
実受理の健全性である。参考に、実 seed の既存正 report を変えず、
wire に余分な step だけ足すと ExactSelectedReport, ReadsProblem, ReadsMarks を
保つが checker は false（actual_seed_separates_reference_reads_from_canonical_checking）。
したがって古い独立読取述語だけがこの checker の全フィールド認証ではない。
任意に構築した外部 Packet の安全性、B、Rust 型付け、body の型付け、
関連型や旧 C561/G20/G21 一般の書込み trace は、ここで完了としない。
