# C574 | I-111 S1 の固定目標を閉じた

`Emit574.frozen_surface_S1_goal : SurfaceS1Goal573` を証明した。凍結した C573 の定義は変えていない。任意の同じ located File と実 call に対し、元ソースから実行可能な一つの生成器 `Emit574.emit` が全 14 条件を満たす tape を返す。仮定は元の `SyntaxScope` と `CallAt` だけ。外から CheckedTable、型付き著者、選出済み表、適合モデル、signed lane を受け取らない。

## 始点と範囲

- 実開始 `2026-12-02T02:27:03.491448Z`。統合 [`dafc59e8`](https://github.com/momota1029/yulang/tree/dafc59e8f459012345123c374858ff30c7712323) の standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`（I-113 まで、STOP なし）を最初と途中で読み直した。C573 完了から再開、復旧なし。公開は `work/dots-main` のみ。
- I-111 S1 の第二周。C570 の独立な located grammar を入力にする。統合の Rust parser と spec を変更しなかった。最新 I-113 の本物の四入力の回復 0 は [C572 検証](dots-cycle-572.md)（同じ統合 blob）を参照。Rust/Yulang2 実機をこの周に再実行したとは数えない。

## 生成・検査の証明

1. [top/child/registry](https://github.com/momota1029/yulang/commit/d154d1cb22b8e332870fe660a37b08b6a34f7a53)。任意の元 File で `top_catalog_exact` は添字に対応する元文の shell・span・bytes を両向きに照合する。 `child_catalog_exact` は元の SpanScope のもとで独立な `OriginalPieceAt` と正確な slice・元 owner の両方向被覆を示す。`child_catalog_order` は別に厳密順を示す。 `registry_catalog_lookup` は同じ元 ordinal で元実装を読み、同じ head の候補を落とさない。
2. [固定命題の証明](https://github.com/momota1029/yulang/commit/f6c510b589d86b491d3bf76ceedd8b41a9c5f0c5)。`original_link_decision_exact` は任意の候補 link の有限判定と独立 `OriginalLink` の同値。 `link_catalog_exact` は全元番地（最大 `8n²` 個の候補番地）から安定濾過し、`link_catalog_order` で元順のまま。`gap_catalog_reads_exact_bytes` は元の LF gap を空端も含めて返し、`ordered_cuts_of_syntax` と `whole_bytes_from_faithful_gaps` は元の単調範囲を接いで全文を復元する。構文 decoder は元 top lookup、実 span と子の被覆だけから全 located statement を復元する。これらを組み合わせ元の `SurfaceS1Goal573` をそのまま証明した。
3. [任意候補 tape の検査](https://github.com/momota1029/yulang/commit/1408611e6adb454bcbdc8e079d8e59880107d61b)。`check_source_tape_exact` はすべての f,q,t で Bool true と「元 scope 内の実 call c があり、独立 ExactTape f q c t」とが同値。生成器と C573 の独立 exactness の一意性を使う。サンプル実測 `[true,false,false,false,false]` は正しい seed、同じ span の子 bytes 置換、子の複製、where role だけ変更、元実 call でない番地の順。型規則や K2 の判定ではない。

## 実例と境界

- `general_emitter_certifies_five_original_inputs` は seed、再帰 Keep、重複 impl、UTF-8 `束ねる⛄`、`%{u}` の五本すべてに**この生成器**を適用して exactness を示す。seed は C573 の独立に手で作った tape と同一。実測 `(481,481,some 11,11,[3,4,6,8],12,12,10)`（元/復元 bytes、復元文、子、元 registry、参照、gap、call owner）。重複 declaration の元 list は `[3,4,5,7,9]`。同名 method の別 role 5,9 は両方保持。末尾 LF を外した実入力でも 480 bytes で、先頭と末尾の空 gap の欄は残る。
- [再帰・補間の対照](https://github.com/momota1029/yulang/commit/449561821039f2b6e82d99c3d2e0698b72a79fcd)。元の第三入力 `[loop 0].show_pack ()` は 478 bytes の本物の scope 内入力。call 10 から元 receiver 9 と role 5 を保持した。独立な where offer は `unsettled` で正の選出がなく、K2 で拒否したとは主張しない。旧 C570 の `SyntaxScope`・`CallAt`・`SelectsDictionary` を全部同時に満たす同範囲の raw `"%{z}"` も保持した。元 binder 名ではない `z` の対照から、元の選出を補間の型付け証明には使えない。[次段境界](../design/dots-cycle-574-s2-handoff-guard.md)。

## 検証

公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。追加 4 module と 4 audit の各ソースを `lean -j 1 --trust=0 -DwarningAsError=true --root=...` で検査し終了 0。その八本を GitHub 固定版から取り直し、byte・blob と同じ対象検証を独立再実行、すべて終了 0。四公理監査の出力が byte 一致、39件（23+4+3+9）、標準の `propext`、`Classical.choice`、`Quot.sound` のみ。新規 `sorry`、独自公理、`native_decide` なし。Frozen C570/C573、spec、parser、旧 checker、署名段は変更しない。集約 `Yulang.lean` は新 import 四行の追記のみ。

個別の古い試行である分割ファイルの検査は時間切れ、並走中の初回 audit は終了137だったが、確定したソースで上の対象検証・読み戻しを完了した。高速な最小構文デバッグ用コピーは正式検証や成果に使っていない。全体 `lake build`・`tools/verify-lean.sh` は dot では実行せず、全体 PASS は主張しない。利用量上限の値は不明。

監査ログ SHA-256: エミッタ `dc60b7bc5426afe661013ce14cf352a2c5e958ad2b08bb35b69a72fa98b2158d`、再帰 `4816dfb809fa02db6699bab4969c2aad8ce77f4efe945f4e9671fc1f74f80307`、raw `77e7fe3cf1895377f5284a990a17ca6978f413152ae3f93fe051b7d2e3c68628`、候補 checker `239818a09bc76c81d5608b102d97fedcec1d53fff37b504fa62b581f019650cc`。

## 次

次周に、同じ実 source tape を入力にする S2 の型付けと制約生成の目標を固定する。実 int 注釈を読み、RHS と return を別 slot にした片方向辺、および呼出しの実 alias を独立に照合。literal where が読む再帰 head、補間の型付け、全ソースの Rust parser 正当性は別の義務。意図しない新仮定を追加しない。今周には新しい意味論の決定や質問ノートはなく、次段境界を整理しただけ。

最終照合 `2026-12-02T03:17:25.229Z`。canonical と legacy の完了心拍を同時に置いた。
