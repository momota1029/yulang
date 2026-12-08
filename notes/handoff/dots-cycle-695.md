# dots C695 / I-144：実際の残余を再開し、ground の残る反例を固定

- 開始 2026-12-08T04:34:07.068Z、報告 2026-12-08T05:24:07.521Z（50.01 分）。書き込み先は `work/dots-main` のみ。
- `integration/m1-final` の最新取得は `81f3d9ce9f8682460bb8637e7a3661f1582c8533`。inbox I-144 は `6be6251502c000e7ecf943215f1e2f01e314024b`、常設指示は `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。公開前の再照合でも変更なし。
- C675/C677/C678/C690–C694 の固定定義・命題・反証と、独立に定義した `F` と `Typing` はそのまま。今回固定した ground 版も変更せず、family をつなぐ版は別名 `FamilyHandoff.Joined` にした。
- 固定契約 `0b1fcaf830bdb6a1a763242b0d2e598c66a9059b`、family 追補の先行固定 `726d53c1dc5031b1dafd61902d3297872ac11cca`。集約追記 `ab5732a3f6333bd6c191c28d167da564e1c3a137`。

## 期限判定

| I-144 | 成否 | 証拠 |
|---|---|---|
| (a) F 全体で、**実際に返した** scheme の具体化と弱化だけで全型付けを正確に表す | **反証** | `KernelBoundary.joined_entry_not_full`。下記の ground 入力は F 内かつ admissible で独立に型が付くが、実際の残余だけを返し、scheme が空。 |
| (b) F 全体で、型付け可能な各入力に一つの主 scheme がある | **反証** | 同じ ground 入力。family 側は `FamilyHandoff.joined_family_principal` が unchanged F 全体を覆う。 |
| (c) 拒否された入力には宣言的型付けが存在しない | **証明** | `FamilyHandoff.joined_safe` と `KernelBoundary.deadline_assessment`。任意の scope・宣言数・入力・解釈・計算結果、F 前提なし。 |

反例は旧版だけの観測ではない。C677 の前処理・C678 の再開を Lean のカーネルで検証し、どちらも実際に保留すること、C690 の初段が生成した**同一の残余**を新入口が保つことを示した（`KernelBoundary.actual_begin`, `actual_run`, `actual_models_nonempty`）。最初の具体的な未達は `CoverageCriterion.PendingEmpty`（`first_ground_obligation_fails`）。もう一つの独立な分岐は、初段が既に返した一覧の完全性・主型性。チェックに通った旧 receipt では一覧の完全性を回収でき、独立な最小計算があれば一つの主 scheme も回収できる（`inherited_listed`, `inherited_principal_of_minimum`）。生のペイロードと継続を含む旧実返却を照合した。これらの条件を F に足してはいない。

## 実装・証明

1. **実残余からの再開**（完全性／主型性）。任意の ground AST の実初段が保留を返し、独立な F と既存 ArrowPilot の構造条件を満たすとき、`genuine_handoff_models` は全ての結果で旧残余と返された scheme の弱化後のモデルを一致させる。積と矢印の不変型対照で実際に一件返る。旧返却・旧拒否は保持。非関数リテラル呼出しは根拠つきの拒否として分離した。
2. **具体的な値型・行の証拠**（健全性／補助）。有限代表は元の局所型代入の証拠を持ち、同じ共通出力を比較する。具体探索は選んだ計算を元の残余と scheme の両方で確認する。抽象環境による探索でも、元の残余と書き直した条件に合う一つの計算を返せる。固定した入れ子の実例では予算 79 で得られ、78 では得られず、有限代表のみの探索は 256 でも得られない。積対照ではリテラル優先順で必要予算が 24 から 3 になった。いずれも記録した例の測定で、探索失敗を型エラーにしない。符号付き行はフレームと各枝の証拠から残す。
3. **固定有限代表の限界**（反例／補助）。`A(X)=X→Unit` とすると、局所型を `A(A((Variant₀ X,A(X))))` に含む同じ実 operation arm について、任意の有限個の代入に対し、それらでは通るが新しいタグの代入で落ちる共通目標が存在する（`no_finite_common_target_cover`, `no_static_finite_cover`）。捕捉、署名表、action に依存しない。残余を同一局所代入上の全称比較に整理する説明は厳密だが、一覧や拒否に昇格しない（`authentic_pending_refinement`, `evidence_actual_without_resolving`）。
4. **目標ごとの正確な短縮**（補助）。構造の合う pair・同タグ variant・arrow に対し、固定行・任意の leaf 型で比較の極性を合成する。正の位置の交叉／Top と負の位置の和／Bottom は連言／真として処理する。実装が認識する型木では全局所代入を、全 Top と全 Bottom の二つ、または一つの構造的包絡との比較に置き換えられる（`polarShortcut`, `demand_two_worlds`, `polar_matches_iff_obligation`）。同じ端点二つが通る外側の和は一般には偽。負の位置の和は通る構造例を実行・証明した。比較証明が取れないことは否定でない。record の閉じた背骨については別補題で、隠されたラベルを無視した正確な比較を示した。任意の tail を普通の部分型に替えると偽で、この補題は比較器には未接続。
5. **family 実受け渡しと保全**（完全性／主型性／健全性）。C690 の実初段が返した family 残余を C693 の証明済みコンパイラに渡す。F 内なら、全ての scope・宣言数・記号的解釈・計算結果で、一つの**実返却**が元の型付けを覆う（`fixed_family`, `joined_family_exact`）。全ての実初段保留について、結果が scheme に含まれるか同一残余に残るかのモデル和が元の型付けと一致する（`joined_exact_conservation`）。これは返却一覧だけの完全性ではない。元の Bool|Int 対照と protect 対照は F 外でも型を持ったまま保留、Bool 対照は実返却を確認した。

## 公開版の再検証

```text
C695 EXACT PUBLISHED REPLAY PASS stage1 8e1d361a9764f9365360e375820c299bcdef9c74
C695 EXACT PUBLISHED REPLAY PASS stage2 c9934e232dc9cec33c4ceb6ce243d3aaf4783c69
C695 EXACT PUBLISHED REPLAY PASS stage3 502d8f1e8eb57534122d48fa2c306c6ba98f6007
C695 EXACT PUBLISHED REPLAY PASS stage4 44e7ac7b3c043f155067af32fe118e7be0986bbe
C695 EXACT PUBLISHED REPLAY PASS stage5 8fad6d976d72df15492359c6c14e9f06a3df0590
C695 EXACT PUBLISHED REPLAY PASS stage6 fd1da2bb70cb2bf58090d5269bf3e17ae5409d8b
C695 EXACT APPEND AGGREGATES AND FOCUSED IMPORT PASS fd1da2bb70cb2bf58090d5269bf3e17ae5409d8b -> ab5732a3f6333bd6c191c28d167da564e1c3a137
C695 FOCUSED SIX AUDIT IMPORTS PASS
```

公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。各固定版から新規ソースと audit を独立作業木へ取得し、stage manifest の mode と Git blob SHA、手元ソース、監査出力を照合。**42 モジュール＋監査 6 本、170 公理照会、76 実行ガード**。許容公理は `propext`・`Classical.choice`・`Quot.sound` のみ。集約は既存の 3 ファイルへの末尾追記のみ。全 Lake build、全 `verify-lean.sh`、CI、Rust、Yulang2 実機の追加照合は実施していない。§10.26 の AST・名前解決の信頼境界と表面構文はそのまま。作業途中で一時領域が満杯になったが、旧サイクルのバイト一致した重複ビルド成果だけを重複排除して続行。使用量上限は不明。質問ノートはなし。

Yulang2 との照合は既存の監査表と仕様の読み直しまで。旧監査でも record tail の型注釈は比較できず、今回の隠れラベル補題を旧実機で確認済みとはしない。保留・モデル集合・上方閉包は §10.26.5 の現行決定に従う。

次は (1) 任意の外側の和を有限個の固定例で再試行せず、目標に依存する厳密な分解が書ける条件を切る、(2) その比較を同じ捕捉・符号付き行のまま実 packet に接続する、(3) 旧実返却の独立な最小性を既存の receipt 検証範囲より広く確かめる。
