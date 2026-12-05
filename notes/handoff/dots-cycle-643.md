# C643 / I-125: 既知 receiver の method 優先を固定して両方向を証明

開始 2026-12-05T02:30:01.895Z、終了記録 2026-12-05T02:49:34.779Z（19.55 分）。前回 C642 は完了済み、復旧なし。I-129 を読んだ後の固定第1周。I-125 §11 により、この完了報告後は後続指示を待つ。

## 固定・根拠

- `integration/m1-final` は `fa80f7e214776f4e2720ac2a1cdd9230c5c0980b`。I-129 の回答と spec 6.4 / K2 の追記を一致させ、[C642 質問ノート](../questions/2026-12-05-c642-i125-known-method-role-priority.md) に出典を追加。既知型では可視の **当たる impl** だけを数え、同名の role 宣言だけでは増えない。role 段では別の role にまたがっても **K2 が選出・曖昧より先**。上段に到達した呼出しでは role の goal は作らない。
- [全 guard の対応表](../design/i125-c643/guard-inventory.md) と、別名 `ScopedKnownMethodPriorityI125643` を [固定 b3c52c7b8199](https://github.com/momota1029/yulang/commit/b3c52c7b81995560c24714b289c31932409341e5) に公開。固定行を変更せず、[証明 61a4558909af](https://github.com/momota1029/yulang/commit/61a4558909aff1a8bdfe16ed58548f0fda29a11e) で `scoped_known_method_priority_holds643` を閉じた。土台は C640 の修正版 `written_and_physical_i127_holds640`。旧 B と旧合成・反証を触らない。

## 証明したこと

- 任意の元ファイルの全 UTF-8 バイトと出現について、この断片の独立な書面条件から、対応する受理可能な報告・実配線が存在する。反対に、受理されたすべての報告と配線から、その同じ元バイトに属する独立な書面条件および出力の対応を復元する。呼出し側は候補・モデル・勝者・再帰判定・戻り・default の採否を供給しない。
- field と `with:` の member、owner、型の出所、実引数と使用位置は元の UTF-8 から復元。前置きの旧入力との共有範囲は `kept_prelude_window` で搬送し、変わった実引数は元の窓から読んだ。型はこの小片内の定数文字列本体と既知の enum/struct に限定。上段の declared impl 検査は静的な宣言検査のみで、`InputSite`、head search、K2、role 選出を呼ばない。上段を認識した後で role に逃がさないことは `upper_dispatch_does_not_fall_through`。
- role 段では `role_priority_written` と `a_returning_impl_vetoes_other_roles` で、二位置の非 miss と同じ impl の return を元の行に結び、role をまたぐ拒否優先を確認。default と明示 body、release 一件・投影一つ・源の二物理位置は C640 の正確な配線のまま。上段に role による新規投影は作らない。二通りの return 量化はこの fresh 主要グラフ上で同値（`authored_fresh_readings`、既存 `repaired_principal_readings_agree`）。一般言語の K2 の読みは決めない。

## 検証と境界

- 独立 UTF-8 を読む [15件ログ](../design/i125-c643/known-runtime.txt)。正側は field、companion、上段で role の根 K2 をスキップ、一致が一つ、別 role の K2 と宣言順反転、曖昧と反転、実 impl 不在。原本から得たチェック結果を Lean の両方向の適用に渡す。反転・空配線、別 owner、存在する非 callable な field の迂回、非公開、違う constructor、重複 owner も検査。C635 の43件、C640の12件を別途再実行し既存ログと一致。実ファイルの Bool は通常の Lean 実行、定理と適用項はカーネルで検査した。
- Lean 4.35.0 `-j 1 --trust=0 -DwarningAsError=true`。11モジュールを候補から別環境へ読み戻し、38パスの Git blob を照合して再ビルド。26公理照会：標準の3公理だけ。`sorry`、新規公理、`native_decide` なし。再実行したログの SHA-256：runtime `927e6df5eac32880c8daa19ef0b8a88af780f35572dc7f4a6dcc166f81c0628e`、主要 `521ffa36f847348af58ab34ce594988b45fe580be309e59bc6f9f33c5ae46e44`、部品 `12567a54e1f9aa656020afa0478d192fae32fa0022d20eaa79e239040175622e`。
- 単一ファイル、既知受け手、通常の二位置、一件の実 release。追加上段は単一の関数 field または単一 member の monomorphic struct + `with:`。一般の nominal/import/effect/union/ref、未知受け手、複数 release、宣言の一般的重複エラーや構文全体は対象外。全体 `lake build` と `verify-lean.sh`、Rust コンパイラは実行していない。使用量枠は不明。公開先は `work/dots-main` のみ。
