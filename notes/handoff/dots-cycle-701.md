# dots-main cycle 701 / I-146

UTC start: 2026-12-08T10:27:26.421Z; sealed: 2026-12-08T11:17:30.778Z; elapsed: 50.07 min.
Reread `integration/m1-final` at `b228e55bd25be919d3370601ae44842981ff00a5`:
standing orders blob `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`, inbox blob `e53f20bfdfd3d95e4489bafed320c1e25060b76b`.
Latest code pin: [`2099f684d5afec1d2edfe9c35ba4625f1e5cb7de`](https://github.com/momota1029/yulang/commit/2099f684d5afec1d2edfe9c35ba4625f1e5cb7de).
Changes are restricted to `work/dots-main`. [次の作業と境界](c701/scope.md)・[計算された条件式](c701/guards.md)。

## Verified progress / 検証したこと

1. **自己適用と高階の引数を実際の構文から生成。** `actual_retained_display` は、
   未選択だった `\f -> f f` について、実際に返した検査済みの型と宣言的型付けの
   全結果が一致すると示す。 `actual_tree_readback_exact` は呼出し・束縛変数・リテラル・組を
   合成するすべての木に拡張。`positive_call_trial_checked_exact` は root とリテラルを
   組・variant で構成した任意の引数に拡張する。
   `read_value_in_order` と `read_row_in_order` は任意の割当てで型と行の極性を別々に確認。
   `all_higher_payloads_are_actually_checked` は任意のその種の payload を取る
   `\f -> f (\g -> g payload(f))` に対して、実際の一つの checked scheme の具体化
   と値・行の subsumption が全宣言結果と同値。二度の反変位置を通る変数を単なる
   「負の位置」と誤って排除しない。同じ証明により、以前は残余だった
   `\f -> f (\g -> g f)` も返る。
2. **注釈付き callback と共有 tail。** 任意の有限な二分木の各葉で同じ名前解決済みの
   操作を捕捉し、Unit 引数の callback を呼んで戻り値を中継する場合、全葉の値結果と
   効果行について宣言的な型付けと実際の検査済み公開 scheme が一致する
   (`any_callback_trace_is_an_actual_checked_scheme`)。各葉の残余行を結合したものを
   共有 tail とし、捕捉は宣言の同一性と全座標ゼロの捕捉条件のまま。
   `original_resume_matches_same_mask_readback` は実際の以前の残余と再開後 plan の両方
   を比較する。元の注釈付き callback と三葉の対照を含む。異なる解決済みの操作は、
   具体化時の値型が同じというだけで一つにしない。
3. **通常の family と let。** リテラル・空 record・解決済み Unit request・組・variant
   の全構文について、任意の centre 割当てで実際の ordinary visitor、有限 ledger、
   既存公開型まで一致する（`family_data_is_an_actual_checked_scheme`）。
   `all_source_sends_are_checked` では request/handler の別の数値 slot を保ちつつ、
   両方が同一の宣言・centre に解決される任意の表で send を確認。
   C700 に残った eager let の初期境界は `lexical_eager_reruns_with_the_actual_binding`
   で切り出した。任意の非空有限 batch で、実際の先読み・束縛・読戻しと
   全宣言結果が一致する (`chosen_batch_scheme_preserves_every_typed_result`)。
4. **捕捉を動かすときの境界。** 古い outward/local demand 全件とコード内の全 site 名が
   割当て番号より手前にあることを示した。 `actual_signed_relocation_keeps_older_prefix`
   は、任意の fresh 初期状態と成功する試行に対し、古い二つの ledger と所有者が
   文字どおり不変であると示す。両方の方針を使う一つの実験用構文走査で、
   `\f -> f (\g -> f g)` の二つの outward demand が実際に得られ、全モデルが一致。
   Boolean がすでに確定した通常の分岐における root の返却も検証した。

## I-146 の受け入れ条件と残り

- §1 注釈付き callback は維持。除外案 `ActionScope.Proposed` を採用していない。
- §2 実保留からの再開・既存の head/tail scheme の両方向比較を、元の対照に加えて
  同じ指示対象の操作を捕捉する callback 積全体で検証。異なる捕捉マスクの一般合成は未検証。
- §3 C700 の 8 対照の共通読戻し経路を変更せず。今回は send、有限捕捉 batch、
  scope によって選べる新しい断片の uniform proof を追加。一般の family 捕捉 record、
  多相の持ち出し、すべての許容された高階・effect 構文の coverage はなお別課題。
- §4–6 最終 `F′` と外側の入口、(a)–(c) をまだ固定していない。列挙済みの実装断片を
  合成して部分証明を得ただけで、三周期限は開始していない。新しい仕様判断は不要。
- 次は `computedGuard` の実際の call-result slot に Boolean 条件を付ける合成規則。
  型付け可能だが joint 試行が未選択の対照は、元の残余を保つ。値だけを Bool との交差に
  狭め、元の行を保つ plan は検査済みで、全宣言結果と一致。実走査への接続は未完。次に、relocation を
  一つの反例だけでなく構文で決める外向き捕捉のクラス全体へ拡張する。
- 表面の仕様、凍結済み定義、既存の Rust、パーサーと名前解決器の信頼境界に変更なし。
  全体のビルド・主型性・外側の拒否定理を完了とはしない。

## 検証・公開

- Lean の追加 60 モジュール、focused audit 13 ファイル。
  Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) を使用。
  作業コピーと、GitHub の固定 commit から取得した別ディレクトリの両方で、モジュールを
  依存順に `lean -j 1 --trust=0 -DwarningAsError=true -o …`、公理監査を同じ
  `-j 1 --trust=0 -DwarningAsError=true` で検査。追加した監査の 214 照会は
  `propext`・`Classical.choice`・`Quot.sound` の範囲。新しい公理や
  `sorry`・`admit`・`native_decide` なし。
- 中間反映: [段階 A](https://github.com/momota1029/yulang/commit/3f63749ba4bf04b54a9b9932f38839ccd9ded5b0)、[段階 B](https://github.com/momota1029/yulang/commit/8b0422d1e0306a3bb74dc8ab21dd853e52eb35bf)、[段階 C](https://github.com/momota1029/yulang/commit/c6581d8b15a160ea0d4edc759b1c81a25a447efb)、[段階 D](https://github.com/momota1029/yulang/commit/d62d8ee9bd0eefd867e1d96ecfa8f039ff75e50a)、[段階 E](https://github.com/momota1029/yulang/commit/413241f734912e89cd15f0d83e298044139c7ee3)、[段階 F](https://github.com/momota1029/yulang/commit/bc875687d1093860829e0a965b4b7758498de59e)、[段階 G](https://github.com/momota1029/yulang/commit/5ee763f2fc9cbc0057c8bfab4399ad27d8b22673)、[段階 H](https://github.com/momota1029/yulang/commit/5290eeae553116d05ded7ad185dbca22acfc6acb)、[段階 I](https://github.com/momota1029/yulang/commit/d73ee66a38acefd749bb21cbaad08a75b8b2834e)、[段階 J](https://github.com/momota1029/yulang/commit/aff5a98691ac427df6493171101e009d9f41e39a)、[段階 K](https://github.com/momota1029/yulang/commit/6bd8bcdd353e0dfa2c2908e26ab01423269c68d9)、[段階 L](https://github.com/momota1029/yulang/commit/072b46b212d2c453eafa7ada1a776ea677ba0698)、[段階 M](https://github.com/momota1029/yulang/commit/2099f684d5afec1d2edfe9c35ba4625f1e5cb7de) 。GitHub 比較の 82 パスを照合、差分は許可された
  新規ソース／検証／メモ、2 ファイルの import 追記、心拍のみ。既存依存は検証済み
  生成物を利用。初期の深いシンボリックリンクを作業用リンクだけ短縮した。
  独立再検証で依存段階の順序と出力先指定を直して再実行し、すべて通過。
  同じ独立環境で追加全モジュールをまとめて import する focused consumer も通過。
- 追加対照の一回検査: 入れ子の組・variant（scope 3、port 次元 2）、四葉の callback 積、
  外向き捕捉は実読戻しあり。計算された条件式は実読戻しなしのまま。
- 常設指示のとおり全体 Lake build と `tools/verify-lean.sh` は Dot では未実行。
  使用量の残りは不明。利用者向けの承認待ち・未発行成果を完了とはしていない。
