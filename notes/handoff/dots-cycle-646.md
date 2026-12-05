# C646 / I-132: role 段の保持 release を元 UTF-8 に結び直す

開始 2026-12-05T05:26:54.045Z。C645 は完了済み、復旧なし。integration `a962b13910fb4c1c9bf6b014a75ddfe9a6cb940f`、inbox `f19a8181681556a1ef34066089b0c8f30eb0de30`。I-132 の固定第1周。[監督役の C645 独立監査](https://github.com/momota1029/yulang/blob/a962b13910fb4c1c9bf6b014a75ddfe9a6cb940f/notes/design/supervisor-audit-2026-12-05-c645/README.md)で A・C と上段 B の合格を確認。role 段の B だけを直した。[固定コミット](https://github.com/momota1029/yulang/commit/5c7b19f9f22c1ba015ba3ef6831a3933bbd5ec75)、[証明コミット](https://github.com/momota1029/yulang/commit/05bbe37f52f58305831269ec286a6bbb1dcde7cb)、[全 guard 表](../design/i132-c646/guard-inventory.md)、[証明案内](../design/i132-c646/proof.md)。

## 結果

- **健全性・完全性と出典:** `scoped_known_original_role_holds646 : ScopedKnownOriginalRoleI132646`。任意の元バイト列と元の呼び出し出現について、独立な書面の証拠から対応する検査済み報告・実配線を得る。逆に、受理されたすべての組から、同一の元バイト列・出現の書面上の結果と出典を回復する。一件の producer release の左右について、型と本体の選ばれた宣言、明示／既定、元 UTF-8 の各半開区間を確かめ、その四つの位置を保持 release の公開欄に反映する。
- **選出と実配線:** `preserved_reports646` は任意の入力で旧報告と新報告の存在が同値であることを証明する。候補なし、曖昧、K2、上段の選出・曖昧も変えない。 `public_role_physical646` は同じ公開配線の実端点と正則 solver の対応を保つ。`checked_role_public_bytes646` は、受理された各配線の四つの公開 origin が元の slice と結びつくことを直接示す。
- **独立監査の元例:** blob `0b63ed3aa24ee28f7a3962fd90ce945b26f9ba9c` の同一バイト列。旧 `.kept 12` を再現し、右の型 `[800,805) → [797,802)`、本体 `[865,876) → [862,873)` を確認した。旧の本体範囲は不正 UTF-8。`late_role_source_written646` は decoder に依存せず適用前提を全て証明し、その構成の全文と実ファイルが一致する。 `late_role_both_ways646` はその原本に両方向を適用する。
- **対照:** 前置きと型／本体の長さを変えた多バイト入力、型／本体それぞれの明示・既定の混在、二位置 impl より後ろに選ばれた明示 child impl を置いた形も確認した。旧座標の型だけ・本体だけ・両方の差し替えを、配線だけ・receipt だけ・両方で拒否。宣言番号・既定印・綴り・呼び出し出現の改変も拒否。C642 の Visit、二つの K2 順序と C643/C645 の上段・範囲も維持。

## 検証

公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)、`-j 1 --trust=0 -DwarningAsError=true`。新規7モジュール、authored・実行用の2モジュール、公理監査を focused 検証。実ファイルと改変の [25件](../design/i132-c646/runtime.txt) は終了0。[公理ログ](../design/i132-c646/axioms.txt) は23照会と全205宣言（私有・生成分も含む）を検査し、許容された標準三公理のみに依存。`sorry`、新公理、`native_decide` は使っていない。
C642 15件、C643 15件、C645 20件、C635 43件、C640 12件を未変更のまま再生し、すべて公開済みログとバイト一致。監督役の未変更 probes は [Axioms](../design/i132-c646/supervisor-axioms.txt)・[Directions](../design/i132-c646/supervisor-directions.txt)・[Runtime](../design/i132-c646/supervisor-runtime.txt) が終了0。これは C645 の監査の再生であり、I-132 に対する監督役の独立監査ではない。

## 範囲・次

I-128 の producer 書面 head 一意性は維持。既知受け手、元の単一ファイルと二つの普通の位置、一件の release／投影。公開 origin 四欄以外の shadow 内部位置を一般に翻訳する主張ではない。旧 C645 の凍結命題・証明・反例、spec、計画、Rust、integration は変更していない。全体 `lake build`、`verify-lean.sh`、Rust、Yulang2 実機は未実施。採用・優先は既存 spec 6.1・6.4、使用量枠は不明。
**I-132 の独立監査待ち。** その監査が integration に現れるまでは I-131 の固定や周の計数を始めない。公開は `work/dots-main` のみ。

GitHub に公開された固定・証明・素材の19パスを SHA 照合で読み戻し、別作業パスで再ビルド。実行と公理ログはともにバイト一致。SHA-256: runtime `291ce46c039a6605cd4ed450e4a2ca94fc5190e77d209c84ea88301519087be4`、公理 `4aa454f6d9d288f69f978d3b6f33f7e4c7dc36849d1060fa41508e4e9156170c`。
終了記録 2026-12-05T05:36:20.524Z（9.44 分）。
