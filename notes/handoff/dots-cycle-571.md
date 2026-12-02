# dots cycle 571 — I-112 の修理段を固定

- 開始 UTC: `2026-12-01T23:26:07.751107+00:00`
- 最終報告の作成 UTC: `2026-12-02T00:16:12.647Z`、開始から 50.1 分（上限 55 分）。
- 公開先: `work/dots-main` のみ。

## I-112: 修理段 1/3

I-112 を `integration/m1-final` の先頭 `534af4505485976f02966760e8fff0c4eacb4f35`、inbox blob `d17b7e469a28d06235dd373cacf354ee8f6075f1` で確認。STOP なし。C570 の固定命題・旧 G13/G14/G16/G20/G21 は無変更。[設計](../design/dots-cycle-571-i112-original-repair.md)の `OriginalRepairStage571` を固定した。**今回は新命題の成立を証明せず**、固定命題を引数にして、その全前提に合う実入力を渡し、得られる受理・拒否を Lean で型検査した。

| 節 | 実入力と固定命題の適用 |
| --- | --- |
| G13 | `apply_actual_group`: G13 の実宣言 75、5 引数、binder `[8,9,8,8,9]`。実可視列・ヘッダ検査・raw root K2 除外を満たし、捕捉が元の最初の引数と一致する。元の状態に適合する具体モデルを確認。等式は選出前の条件に入れない。 |
| G14 | `apply_actual_projection`: 宣言 83 の一つの非一点 record 入力と元の 3 出力。双方とも元の状態に適合する二モデルを実際に構成し、optional の出力先でのみ complete tape への適合が分かれる。空でない全出力番地ごとの両端と元等式を渡す。 |
| G16 | `apply_actual_two_handoffs`: 同じ `Frame` に入る実宣言 218 と、親・兄弟へ渡す二経路。後状態の単一モデルを渡し、二経路の送出と受取をともに適合させる。経路表の照合と元 trace の書込みは別。eligible な全経路の列挙は未実装。 |
| G20/G21 結果 | `apply_actual_G20_result` / `apply_actual_G21_result`: 同じ元 trace で辞書の子 `[57,58]`、writes の元番地 `[[72],[72,0],[72,1]]`。正本は通り、writes だけを消す／順だけを逆にする／辞書の子だけを入れ替えるレポートは通らない、という適用。正本は実 Event・選出の元 trace から取り、レポートの自己申告には戻らない。 |
| G20 三レベル比較 | `apply_actual_three_level_G20`: C534 の元 trace で正しいレポートには書込みが無く、上の実 3 行を差し込んだレポートは拒否。比較例の外側は旧 invariant constructor で、C551 の非空 declared window を同時に満たした主張ではない。 |
| G21 raw | `apply_actual_G21_lowering`: 元可視候補・実引数・下上 origin の四番地で、row、unused 2 つ、rigid scalar の全 4 位置を復元する。全位置で正の lowering 証拠、fit の実モデルあり。同じ番地・端点・payload で子だけを `app 21 []` にした入力は拒否。別の実可視候補に書かれた `app 21 []` も、元端点側が int のままなので独立関係では拒否 (`apply_fixed_lowering_to_the_actually_written_other_candidate`)。 |

## 旧境界での独立対照

- `whole_551_checks_are_oblivious_to_any_new_write_list`: C551 の両 whole checker は、同じパラメータのまま結果の writes を任意に変えても Boolean が変わらない。これは `OldElectionBoundary` の従来の exactness を前提とする全称の証明で、単なる fixture の空の成功ではない。
- `actual_old_selection_accepts_the_original_and_all_three_result_substitutions`: 実二子の元 trace で、旧 **選出境界** `OldOriginalSelected` は正本のほか、三種類の結果差し替えも満たす。C551 whole checker に同じ入力の非空宣言窓があるとは主張しない。
- `old_slot_interface_checks_the_forged_child_if_the_supply_renames_it`: 旧 row/unused/int の供給に raw の書換えだけを足すと、同じ実 endpoints で通常拒否される bool の子が旧局所 slot インタフェースを通る。元の primitive 照合と新しい独立な証拠では拒否。監督 README の現象を再現する別の定理であり、未収録の監督 probe の再実行ではない。

## mixed 例が旧来の選出まで届かない理由

`there_is_no_old_named_election_on_this_original_mixed_candidate` を追加。この同じ mixed 状態・元候補について、任意の旧 named 選出規則・レポート・B6 atlas でも `OldOriginalSelected` は成立しない。普通の `Head` 変換は row を含む head を変換せず、旧 `DeepRead` では primitive の書かれた `app 20 []` に対し、元の rigid int の両端が ordinary leaf なので証拠を構成できない。join head でもない。新しい raw 位置判断の正例と矛盾せず、この fixture を旧 whole checker の正例として再利用してはいけない、という局所境界の証明。言語としての拒否宣言でも、新しい所有者判断でもない。

## 検証と公開

- Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)。`lean` tree `4acfaa8e921b57571fe5b410f969c760bf1c83e7`。integration と作業ブランチで事前の Yulang 9,599 blob が一致。閉包の既存ソース 5,113 個を Git blob で照合し、依存まで一致する 4,691 個を再利用、422 個を指定範囲で再コンパイル (422/422、失敗 0)。
- `lean -j 1 --trust=0 -DwarningAsError=true` で新規 4 モジュールを生成し、独立 Audit 3 本を実行、いずれも exit 0。各 Audit は他の Audit を import しない。計 40 宣言の公理出力は 3 件がなし、37 件が標準集合 `propext` / `Classical.choice` / `Quot.sound` のみ。独自公理・未証明の穴・ネイティブ判定なし。全体 `lake build`、`verify-lean.sh`、Rust はこの周では未実行。
- 三つの focused 検査ログは公開前後で byte 一致。SHA-256 （original / old control / named boundary）: `842cafdbf86215afb116b833cb955d635c0fa17999a570a63f0f9605481d14bb` / `453d85f59aca081f1e2941e338767d00233f180aa29f1870ac9c9906c0aad38c` / `e05da77b07d39ba66551c3d55376a64268b00b64a3ea0d24e59d13a00d3c70d4`。
- 初回公開 `fc0588aafd14f5a1ebb4f40a573b9f1f0437abc8`、旧境界対照 `cecf337e95f835767b1f3ad4f213a084097c256e`、mixed の旧選出境界 `b5cbb01df96ddea99677cc7dec5ae0d9294fd146`。公開した 7 Lean ファイルは blob 本文から別の再生用ツリーに復元して、上の検査を再実行、exit 0。設計と集約 import も元テキストと一致。成果差分は新規 Lean 7、設計 1、集約 1 (import 4 行の追記だけ)。削除なし。spec・parser・統合ブランチに書込みなし。利用量の残枠は不明。

## 途中で届いた I-113

統合先の新しい `dafc59e8f459012345123c374858ff30c7712323`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893` を確認。parser と spec が更新され、Lean tree は今回と同じ。新 parser に変えた四本の再生・最新 spec の節への照合は指示どおり次周の最初に行う。この周で新 parser が 0 recovery になったとは未確認のため数えない。旧 C570 の再現結果は旧版についての記録として残す。

## 次 (2/3)

1. I-113 の parser 四本を元の `(list 'a)` のまま再生し、spec を最新の節へ引き直す。そのあと G13 の exact center tape と全モデルの同 binder 適合、G14 の exact projection tape と端点定理、G16 の exact journal と同じ後状態の定理を、新しい実前提から閉じる。
2. G20/G21 の結果側は既存の `eqTree` / `eqResult` / `eqG09WriteSequence523` で木・判定の子・順序付き writes の一致を実装。G21 の raw 側は `readOriginalKindInput` の完全性と `site_check_exact` を使う。実ソースから raw を取って提示子と照合し、固定の basic/row だけで両方向と適合モデルでの意味を示す。
3. 選出済み trace の番地に結果検査と局所 lowering を合成することは、両能力を別々に証明することと区別する。今回の二子 trace は結果側、mixed 四位置は raw 側の別実例で、同一 source の end-to-end ではない。C573 が期限。閉じない部分を一つの名前つき残余にし、I-111 へ戻る。signed lane、K2 のモデル別/共通一本の選択には進まない。質問ノートなし。
