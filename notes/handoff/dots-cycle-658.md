# C658: 限定 fallback と実際の先行 release を同じ原本に結ぶ

- 統合基準 `1258475ea30ce155b49846f96b4a588a854902c7`、standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `d29455b7cfb46f7da72760f718b66f3c3a536bd4`。C657 終報 `02082f8b588e037841c5aaa290b94e8ab63cf6f4` から開始。今回は I-134 の**固定前**の作業。固定命題・計数・統合枝は変更していない。

## 限定 fallback と先行 producer の出典

- `producer_at_exact658`、`evidence_exact658`、`evidence_total_on_authored_producer658`。入力は元ファイル・パス・出現だけ。fallback 側の選出に頼らず、同じ元の末尾と callback に対し、実際の先行再帰宣言、直前の release、射影 RHS と両方の子の型・本文を読む。原本上の producer があれば七つの窓も必ず得られる。
- `report_exact658` と `checked_report_exact658`。宣言的な原本関係と完全な報告の受理を両方向に証明。先行 producer が存在する場合だけ、限定 fallback の報告に必ず添える。元に存在しない producer の提出、実在する producer の省略、位置のすり替えを拒否する。`report_erases658` は追加欄を忘れれば C657 の結果全体が元に戻ることを示す。従来経路にすでに含まれる証拠や診断は失わない。`previous_result_keeps_exact_priority658` は旧入口が結果を返す場合に受理できる報告がその旧結果だけであることを示す。
- `actual_retained_fallback658` と `actual_fallback_is_physically_anchored658` は [574 バイトの entry と 48 バイトの子](../design/i134-c658/README.md) に適用した前提なしの Lean 定理。子から role の literal 本文を得る一方、entry の再帰 [501,522) と release [524,542) を別に証明し、七つの窓すべてを実バイトに結んだ。先行 producer のない C657 の小例では、正当な fallback を保ち、どんな偽の producer も拒否することを証明した。
- `located_producer_ignores_terminal658` は以前の solver carrier にある末尾呼出し用の欄を変えても、先行 solve とその物理窓が変わらないことを示す。実ファイルの末尾束縛名変更でも再現。これは末尾に実際の再帰 consumer が書かれたという証明ではない。

## 名目側・where の境界

- `nominal_absence_at_exact658`：一行の companion なし struct と、別名の companion が実際にある struct を区別し、元の末尾と静的スコープに結んだ。対象名を持つ field や companion、壊れた・重複した宣言、未知の owner を「上段なし」と誤認しない。221 バイトの裸 struct は原本から Lean で確認。別名 companion は一般の Lean 同値と元ファイルの実行対照を確認した。この一例の真の元バイトから末尾までの全 Lean 再生は時間上限内に通らず、合格には含めていない。 `nominal_absence_has_no_literal_dispatch658` により、この追加の読取器から旧入口や限定 literal fallback が起動することはない。名目型の role 選出を実装したわけではない。
- `opaque_where_result_uniform658` は、where の直接引数が受け手の捕捉変数から外れている場合に、この断片の直接-cycle 判定が payload に依存しないことを示す。`direct_field_demands_cyclic_payload_iff658` は単純な一フィールド捕捉の場合に、直接その変数を要求する節があることとの同値。63/64 バイトの [対になった原本](../design/i134-c658/source-boundaries.md) では `Q(E)` と `Q('a)` の実窓を読み分けた。抽象的 cyclic payload は対照のみ。where の成立、一般 K2、実配線、辞書は証明していない。元の fallback の where-free 制限は変更していない。同じ幅で `Q('r)` と書いた第3の原本は読み取りの段階で拒否され、行 binder を値側に送らない。
- 実行対照では、子の import パスや本文の変更を古い結果では受理せず、独立した entry の producer は維持。二つの可視候補の順を逆にしても曖昧で、勝者と候補順を報告欄に捏造しない。callback を `E::o()` から純粋な `true` にすると行は空になり、以後の二つの出典が 2 バイト移る。今回の条件では role 結果と先行 solve は同一。

## 範囲

この断片の限定結果とその元位置まで。一般の I-134、任意の名目 fallback、where の考慮を含む選出、一般 K2、全辞書・compiler/Rust 実配線は未対応。旧 Yulang2 [ROLE-MORE-008](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/y2-claims-role-boundaries-cycle-2.md#L12) と [C3-ROLE-01](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/y2-claims-record-role-cycle-3.md#L11) は、既知 field 優先と二つの子を使う旧対照。この原本の旧実機での再生はしていない。次は、独立監査の到着を確認し、合成に必要な有限条件を `notes/design/i134-c658/guard-boundary.md` と突き合わせる。質問ノートなし。


統合基準の [§6.4](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L290-L292) と [K2 の優先規則](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L523-L530) も照合した。既知 receiver では role 名の数ではなく、実際に当たる可視の impl を扱う。複数 role に及ぶ K2 は曖昧性や選出より先だが、field または companion で決着すれば role に進まない。今回の限定版から一般の判定へ進む際は、この区別を保つ。

## 公開・検証

- 開始 UTC `2026-12-05T21:33:57.650Z`、終報の確定 UTC `2026-12-05T22:24:04.848Z`（経過 50.12 分）。コードは `work/dots-main` のみ。最終検証対象のソース固定は `9aff9c024b67ee0952f208ecd1fa9bc98ca58444`。
- 検証済み公開版からの [focused replay 全文](dots-cycle-658-focused-replay.txt) は全段終了 0。公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。公理出力 80 件（異なる宣言 74）、標準公理 `propext` / `Classical.choice` / `Quot.sound` のみ。新しい元ファイル実行対照 44 件を通過。[原本照合](../design/i134-c658/fixture-audit.txt) では 7 ファイル、21 の半開バイト窓を別に確認した。
- [旧対照](dots-cycle-658-regression.txt) は 116 件。初回に C640 の fixture を含まない作業場所があったため、旧テスト 14 本の公開 blob と照合したうえで、既存の正しい現地 fixture を使って対象を再実行した。限定 fallback の旧対照と既知 field 優先を含む。
- [公開差分の SHA 照合](dots-cycle-658-integrity.txt)：検証対象の変更 61 ファイル。同じ終報までに既存 `lean/` の差分は 5 パス・123 行追加のみ。公開途中で出力上限により長い集約 3 ファイルが短くなったが、`516adfa5d63188fc60c61f56099a9643fb327a7b` で C657 の正確な各 blob の全バイトと今回の追記に復元し、最新先端のハッシュを別照合した。[差分ゲート全文](dots-cycle-658-verify-lean-no-build.txt) は終了 0（3607 チェック、`verify-lean.sh --no-build`、基準は C657 公開 Lean ツリーの再現）。仕様・既存の凍結モジュールを変更していない。
- 全 Lake、全体公理ゲート、Rust ビルド、Yulang2 実機は未実施。使用量の枠は不明。

### 主な公開固定

| 作業 | Commit |
|---|---|
| 先行 producer・原本報告の定義と対照 | `e8384f382a53f39e498f7485ed37cb99116b4b73`、`b10cf40a788f1cff153ba35978757bed67afb1cd` |
| 実原本の最終適用・先行 release の窓 | `daabab5d322daf34cf1cd9c817cdedba6da28d1c` |
| 補助 source reader の凍結前境界 | `8f72260e81c3bb308ddf270fdc8ec9d0c6bcc009`、`2718bbc61e43e717928a6f76e94f64d4948ccb9f`、`293d795882a2d3aef3aae0979b246355a26b8d7a` |
| 旧結果の優先・作業範囲の回収 | `9aff9c024b67ee0952f208ecd1fa9bc98ca58444` |
