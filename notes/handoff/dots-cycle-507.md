# dots-cycle-507

## 起点と途中の指示更新

開始 2026-11-29 06:30 UTC。C506 完了・先端 `9b03a4a345286b2a2ed108f2a99c41d912d61ccb` を確認。`integration/m1-final` の `22980fdb529acc39fcfbe5b64f887630b4f171e0` で常設指示 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と I-102 を再読。全面 STOP なし。

20 分の中間公開の直前に integration が `581cd039ab71f3b115d881c661076596a314e5c6` へ進んだ。先端検査は書く前に止まり、新旧差分が inbox に I-103 を追記した一ファイルだけだと確認して全文を読んだ。権威の blob `77e18978b7bb48194bdd1cf55f293d7849777001` を変更せず二親コミット `17e944404b038b6d1ac1ef4ea444cb8aec2e327f` で取り込み、以後はその権威に合わせた。元の I-102 の `SourceSupply` は書き換えない。I-103 は「同じ元の出現で、ある捕捉で実 native 照合が成立するなら、ordinary の正の衝突証明書を出さない」。需要全体の保留・拒否・選択は追加しない。モデル名と利用予算は不明。Yulang 証明は委譲なし。

## I-103 の結果

- **新しい固定供給命題（健全性／完全性・適用範囲つき）**。`SourceSupply507` を `GeneralDeclarativeI65I74GuardedSourceSupply507.lean` に固定し、`fixed_guarded_source_supply_holds_on_independent_original_stages507 : SourceSupply507` を証明した。任意の旧 FullProblem と実 root/where 出現、そこを focus した任意の独立 `SourceLedger502` に対し、実 visit・frame・物理 support の許可、符号付き G04・G05 local・守り付き G06 の証明書、旧 Fits と FitsFull の各モデルでの意味が揃う。ledger・外側の prior/event の供給そのものを生成した定理ではない。
- **実 native の有無（健全性／完全性）**。`exact_guard_is_about_the_same_original_cell_and_no_possible_capture507` は任意の問題と元の衝突 key で、C505 の端点別 Bool が、実 roster、実引数、実翻訳、全捕捉・全認可 window で DeepRead が無いという独立の条件と一致することを示す。`checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507` は、この条件と元の独立に裏付けられた衝突が両方あり、かつ token が空のときだけ採用する。単に nominal window が存在するだけでは抑止しない。
- **G04 接続（完全性、旧範囲を維持）**。`g04_signed_source_producer_from_the_new_guarded_supply507` は任意の新供給と独立 ledger 群から旧 G04Producer を返す。旧 `basis.ExactFor` と同じ `InitialSourceGrant502` の符号付き replay が使える。G04 の外側の prior の生成や、純計算的 compiler の実装を進めたわけではない。旧 replay の存在証明では古典選択を使う。
- **G05 接続（健全性／完全性）**。`new_supply_specializes_to_g05_visits_exact_local_protocol_and_models507` は任意の元の到達可能な出現で旧 `G05ExactVisitInputs487`、新 local 述語に対する旧 `G05ExactLocalProtocol487`、全ての FitsFull での旧 `LocalModelEvidence502` を得る。実 roster の .rigidMatch は C506 の stream、.rigidMismatch は実 scope の key、.unresolved は独立不可知と旧二否定を文字どおり保持した有限の実行版。`original_g05_checker_at_guarded_scope_retains_its_actual_reports_and_all_model_evidence507` と `an_independently_guarded_g05_report_has_an_actual_order_preserving_receipt507` は、元の G05 checker でこのスコープの報告を検査・再現する。別の機械を既定にしない。
- **G06 接続（健全性／完全性、旧汎用入口の scoped instance）**。`new_supply_specializes_to_unchanged_g06_interface_at_new_guarded_meaning507` は全ての元の到達可能な出現で旧 `G06FrameInputExact498`、`G06SupportExact498` と `G06ConflictInputExact498 … (GuardedSourceClash507 s)` を得る。最後の主張は全旧 Fits での排除を与えるが、元の無制限な `KnownClash502` についての前提は得られない。C503 ではどんな reader でも無制限の旧衝突入力の契約を満たせないことも検証した。`G06Goal` の本文は不変更。任意の新 ledger の任意の G06 非衝突 lane の Bool は以前と同じで、raw K2 は正の衝突証明書より先。
- **抑止の説明（補助・非分類）**。`every_old_physical_clash_is_issued_or_withheld_for_actual_native_read507` は元の独立衝突ごとに、実発行または同じ位置の本物の native 導出のどちらかを与える。二つは排反。抑止されたことから新しい unresolved/pending、拒否、選択を生成しない。主型性、G07、既定の dispatch、raw K2 ルールには新しい主張なし。

## 対照例

1. **C503 の元の実例**：旧 `KnownClash502` と旧 .rigidMismatch は真のまま、実 native .rigidMatch の token は新 reader にも残る。新 mismatch token と unresolved token は無い。守り付き領域から問題の key が外れること、古い `SourceSupply` の否定、無制限 G06 入力の不可能性を別々に検査。
2. **C502 の実 scalar 子**：元の frame 許可・元の [0] receipt・実 where 子・旧 Fits を保持。owner 77 が未完なら未変更の .unresolved、完了なら守り付き .rigidMismatch と正の G06 衝突。発行許可、局所意味、衝突が同一の実 ledger 上で非空。
3. **認可 window があっても子の実構造が合わない例**：C504 の独立な実状態を Audit 内に再現。外側は認可 nominal、求める子は nominal、実子は ordinary 終端。任意の捕捉で native 読み無し、ordinary の正の衝突は発行し、実モデルでも精密に排除。C504 の actual raw K2 を加えた対照では、局所証明書が正しくても G06 の mismatch 報告より raw K2 が優先。

## 指示更新前に確認した独立の正の結果

任意の元の状態・固定 frame・実 where 節で、元の構造読取りを旧物理行から順に探索し、ordered tracks と三座標の旧 Read を新しい capture を選ばずに証明書として返す。同じ旧 labelled table を共有し、物理行を選んだ後は子の証拠の直積を作らない。`constructive_original_correlation_at_fixed_frame_is_exact507` は任意の元の site で旧 binder の全三座標・mixed head・その where 子の旧 Nat wire と同値。`named_availability_witness_search_is_exact_for_the_unchanged_envelope507` は任意の固定元 receipt で旧 ready/delayed の局所データを生成し、既存 raw K2 と物理 attach のガードを保持する。

`whole_positive_at_fixed_frame_is_exactly_old_head_and_all_where_inputs507` は同じ固定 frame の全 where 子を元の ordinal・role・occurrence の順に保ち、その head と各子引数の肯定的意味を一つの任意の旧 Fits で示す。子 impl の解決や関連型出力の発行ではない。C500 の実二節と元の [8,1,1] receipt、誤った位置や発行元、下→中心 bound を二番目の節だけから消した例を比較した。head の存在探索が成功しても固定 frame の where correlation が成立しない例を保持。I-103 到着後は追加の最適化および release 感応度の試作を公開対象から外した。

## 照合と検証

spec 6.3/6.5、`work/dots-audit` `55574b6052ef1534fd0fc36d6d3617ebede59a0e` の X oracle を照合。X13–X16 の主に旧 CLI 型検査の部分観測と X19 の旧挙動差は C507 の型付き証拠と区別した。新規 Yulang2 実機試験なし。I-103 が C504 の質問への回答なので質問ノートを重ねない。

- 公式 Lean 4.35.0。23 新規 production と 8 独立 Audit について `lean --trust=0 -DwarningAsError=true` による focused 検査。Audit 77 行は `{propext, Classical.choice, Quot.sound}` の部分集合。新規 Audit は他の Audit を import しない。
- G05 既存の依存 20 ファイルは作業枝の固定 blob と照合し、旧バイトだけを local で厳格に再ビルドして、変更なしの G05Goal および専用 adapter を独立監査。
- `focused 集約 check exit 0、strict focused Lake Audit 9 jobs exit 0`
- `固定 GitHub バイトからの独立再コンパイルすべて exit 0: base / policy / guarded / demand`
- dot では full Lake・CI・`tools/verify-lean.sh`・Rust 実機を実行していない。新規主型性なし。削除なし。旧 `SourceSupply`、`G06Goal`、旧 Audit.lean・README・spec に独自差分なし。唯一起点更新は I-103 の inbox をそのまま merge。
- `work/dots-main` のみに先端照合付き・非 force。新規 36 項目＋本報告、既存 umbrella 追記・心拍と inbox の上流 merge だけ。総差分 40 ファイル。経過 `約 50 分`。

次: 新供給を使う者への条件を明記して保存し、次の周の最新 inbox を読み直す。G07 へ進むならその場で先に独立した `G07Goal` を固定し、旧無制限衝突は再利用しない。今回 G07 には着手しない。
