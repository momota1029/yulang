# Yulang C623: I-119 固定命題の反例と、独立した元バイト・後相の橋

## 指示と範囲

I-119 の 2 周目（期限は C624）。`integration/m1-final` の `bd3ad172af32b3ec38663972e37c6ea80c5475e1` から常設指示と inbox を取り直し、C622 の正常終了を確認した。対象は元バイトから同じ issuer の一件の release と一つの後続需要まで。I-116、C610、I-118、I-119/C622 の凍結した型・定義・既存例、準備共有／索引／キャッシュ、統合枝・仕様・Rust は変更していない。K2 の「モデルごと／全モデルに同一」の選択もしない。

## 固定命題の反例

`C623Body.frozen_positive_has_counterexample : ¬ ScopedCanonicalSingleReleaseI119`。C622 の [正例](verification/c622/positive.yu)から、実際に選ばれる左の `impl LeftLabel seed` の method 本体を、`"左"` から `rose::one` に変えるだけで成立する。[変更後の 887 UTF-8 バイト](verification/c623/child-body-counterexample.yu)は Lean のリテラルと byte-for-byte 一致し、初期 883 バイトとの差はこれだけ。出力 `type out = rose`、子の選出、書いた等式、二つの実呼出しはそのまま。変更でずれた物理番地は実バイトから求め直した。補助の Lean 実行と実ファイルの切片の突合せでは、左・右・親の欄は番地 87/107/86、バイト範囲 `[574,607)`・`[608,645)`・`[661,663)`、後続 binder は `[868,876)`。この数値照合は本体の証明とは別。

1. `C623Body.positive_original_canonical`、`exAuthoredCompletedRelease`、`exOriginalAfterRead` が凍結した正の前提を全部満たす。`positive_assembled_bytes622` が同じ変更後のバイトを復元する。
2. 凍結した `AuthoredCompletedRelease622` は終端子の role 署名が `str` であることと、出力欄や子の選出を要求する。しかし終端子の **本体** に条件がない。`child` はその場で `.string` を要求するので、改変後は左の実施結果がなく、`realize` は `none`。`all_wires_rejected` はこの同じバイト列・出現・claim で**任意の wire** を拒否する。
3. `counter_file_has_exact_declared_wire623` と `exact_declared_wire_rejected623` では変更後の全候補・物理番地に対応する `ExactReleaseWire622` の wire を作り直しても拒否。古い正例の報告を貼り直した失敗ではない。全称の前向きは偽。旧正例と九つの対照は変えていない。この例が本物の Yulang で `str` を返す、あるいは Rust 実装に同じ不具合がある、とは主張しない。

## 反例に依存しない進捗

- `canonical_original_byte_ingress_holds623 : CanonicalByteIngress622`。任意の `CanonicalSource bytes f q` について `decode bytes = some f`。UTF-8、区切り、行・宣言、二つの末尾呼出しを合成した。値の型、安全札、申告する報告を仮定しない。最初に未証明だったこの名前つき義務は解消。
- `authored_exact_tape_is_the_roster623` と `selected_roster_matches_source623`。任意のファイル、root／child／next の各需要について、実位置と当否を含む厳密な順序つき候補列は実行 roster と同一で、選出位置は独立な `Wins` と一致。role と enum の名前は同名の**位置**が一意であるときだけ取れる。binder の競合チェックも元の出現の一意性に対応。
- `terminal_child_iff_written_literal623`。任意のファイル・実子位置・節と出力について、子の実行がその結果を返すことは、元の宣言・署名・出力等式・enum の出現と、その本体が文字列リテラルである独立な局所規則に一致。凍結した命題に前提を足した定理を採用したわけではない。
- `original_release_write_sites623` と `original_release_grant_use_site623`。正準な元バイトで、実 impl に二つの指定節と出力欄があり、後続呼出しの受け手が指定 binder なら、三書込み範囲と grant の実利用の各 UTF-8 スライスが実トークンに一致。左・右・親の範囲は順に厳密に離れる。
- `checked_release_uses_current_original_bytes623`（G16/G18 の局所合成）。正準入力で受理された組について、両実子が元規則で認めた値が三書込みに入り、完了した issuer は producer/選出 impl の組で、相1 の grant はその同じ issuer の親欄と実際の後続 binder 利用に結び付く。入力の古い完了印を根拠にしない。
- `checked_ground_endpoint_is_the_applied_root_write623` と `checked_fresh_downstream_selection623`（G03b の局所合成）。正準入力の受理結果では前の head は空で、現在の head は実際の最後の書込みである。再生成したグラフは list→enum の一辺で、任意の位置に非空の戻りはない。後続の候補は新しい nominal enum の実宣言から独立に選ばれ、当否を含む全列が一致する。

## 検証と公開

- 公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。別出力先で C623 の **27 モジュール**を `lean -j 1 --trust=0 -DwarningAsError=true -o …`、**7 監査入力・41 公理照会**（重複あり）を `lean -j 1 --trust=0 -DwarningAsError=true …`。標準の `propext`、`Classical.choice`、`Quot.sound` のみ。新しい公理・admission・`native_decide` なし。[実行法](verification/c623/audit-steps.txt)、[初回波](verification/c623/replay-clean.log)、[合成](verification/c623/replay-composed-clean.log)、[後続選出](verification/c623/replay-next-clean.log)。初期の一括証明候補はメモリ上限に当たり、元の復元・元規則・実行の分割で再検証。指示どおり全体 `lake build` / `verify-lean.sh` は実行していない。今回のバイトを Rust で解析・型検査したとの主張もない。
- `work/dots-main` の expected-head、non-force 更新のみ。固定ソースは `b78d21725dfd3d51ca400fe6e29a6c9f33253df1`、`c6b826b6cdd6a950cf3b29bcaa03d001faa6f0f6`、`b1323e9973ee2a9cf158b6b1e058d3c33be4772c`。三回の 42 ファイルは固定コミットからの内容と Git blob のハッシュが手元のバイトと一致。[固定一覧](verification/c623/pins.json)。終端で追記した集約・心拍・報告も別途読み戻す。

## 残りと要判断

固定の前向きを閉じようとする作業は止めた。それに依存する新しい実装・仮定のすり替えはしない。後ろ向き全体もまだ出していない。独立に残るのは、任意の受理で正準字句境界を復元する逆向きと、受理組から独立な `AuthoredCompletedRelease622` 全部を一つに組み立てる義務。[質問](../questions/2026-12-04-dots-C623-terminal-child-body.md)に、まず遅延する案を置き、後日新しい命題名で終端子のリテラル本体を明記する最小案と、通常の `str` 本体の型規則を別途扱う案を分けた。固定命題の書換えは行っていない。I-119 が同じままの C624 は期限の具体的反例を報告し、凍結した偽の方向を再試行しない。追加の意味の決定待ち。

開始 2026-12-04T03:27:09.003197+00:00、封印時 2026-12-04T04:10:47.225Z、約 43.64 分。使用量の枠は不明。
