# dots C698：注釈付き callback の共有 tail と8対照の共通読戻し

開始 2026-12-08T07:27:21Z。終了 2026-12-08T08:17:22.609Z（50.03 分）。反映先は `work/dots-main` のみ。

開始時は `integration/m1-final` の `83c02d802f818053d738329b3ae1ceca16c44d93`、inbox `3018b88b599f084a21715d688b7d593bbf2446eb`（I-145）と常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`、C697 の報告・引継ぎを確認。途中で `b228e55bd25be919d3370601ae44842981ff00a5`、inbox `e53f20bfdfd3d95e4489bafed320c1e25060b76b`（I-146）に切り替え。監査・Callback.yu・spec §5.4–5.5、T2、§7.3、§10.26.5 を読み直した。+20、+40、終了時にも再確認した。C697 の反証と凍結成果、宣言的 `Typing`、spec、main、統合枝には手を入れていない。

## I-146 §1：注釈付き callback を残した

- `explicitStop` は resolved AST の permission を `.only [71]` にした正例。71 は stop の解決済み操作同一性。`only_stop_compatible` は C696 の独立な構文候補への所属を証明する。`ActionScope.Proposed` は今回の判定や実読戻しに使っていない。
- `only_stop_actual_deferred_assembly` は元の実入口がこの AST を保留し、実際に再開したことを確認。任意の family 中心と任意の値型・行結果について、元の残余、再開した plan、一つの自動生成され検査を通った既存コードの上方閉包を両方向に合わせた。追加で permission を `.only []` にした AST は読戻し候補を出さず、任意の中心と結果で宣言的な型なしを別証明。
- これは名前解決済み AST の permission を信頼した検証。狭めた `F′` の確定、表面の高階注釈から同じ AST を得る Rust elaborator の証明、表示文字列の監査ではない。

## I-146 §2：全作用域の明示 head と共有 tail

- `Shared.Name` で、既存の固定作用域の operation head と、処理可能な全ゼロの occurrence を表す visible head を分離。visible head は同じ解決済みキーかつ**すべての**重みが 0 を要求し、ベクトル長を切らない。`checked_contract` は返された表示の解釈が元の内部コードと任意の割当てで一致し、visible head が解決済み許可リスト内にあることを示す。
- `shared_tail_exact`：任意のキー列 `K` と全 Common 行 `r,s` について、`residual K r ⊆ s` は「一つの `e` があり `r ⊆ H_K ∪ e` かつ `e ⊆ s`」と同値。戻り・操作 arm の行を足す場合も `shared_tail_with_arms` で同値。visible head は入力に該当 effect が実在するという要求ではない。
- `flatten_exact` は結合と差し引きの内部コードを全モデルで保存し、`solved_group_joins` は同じマスクを持つ任意の有限ポート集合の減算を一つの tail に移す。異なるマスクを同じ tail にする試みや、解けない裸の差し引きは保留。固定作用域名を置き換えるだけでは足りない C697 の反証を残した。
- 注釈例の Unit→Unit ポートに限定すると、一つの `e` による `(() -> ['a, stop] ()) -> ['a] ()` の値・行読戻しと実保留・実再開が任意の入出力行で同値（`actual_callback_slice_all_rows`）。Core AST そのものは callback の値型・即時行にこれより広い値を許す。その広い全結果について別に `lambda_relay_models` と `only_stop_actual_deferred_assembly` を証明。どちらも既存の矢印・行・名前だけを表示する。
- 任意長の全ゼロの stop は処理できる。正負どちらでも重みが非ゼロなら残り、別の operation も残ることを、元の型付け規則で確認。`checked_port_branch_sound` は、共有 tail 側が実際に生成して検査を通した任意の候補について、任意の中心に適合する割当てと弱化後の結果が型付けできることを証明。ground と高階の全体にこの健全性を一般化したとは主張しない。

## I-146 §3：必須8対照の共通経路

`auditedDisplay` は入力された解決済みプログラムから構成子ごとに内部コードを作り、共通の `Shared.checked` に渡す。対照の期待型・代替・解の証人は入力に渡さない。ordinary の名前付き行、共有 tail の差し引き、ground の宣言、レキシカル閉包の義務を、それぞれ同じ検査の前で組み立てる。形状別認識器は追加していない。

| 対照 | 実行検査とモデル比較 |
|---|---|
| `send`／捕捉 record ラムダ／多相 id の持ち出し | `replay_send`、`replay_captured_record`、`replay_escaping_poly`：family の元の保留、実再開、検査済みコードを、任意の中心と結果で比較。 |
| callback | 上記の `.only [71]` を含め、実保留と実再開の全結果を比較。 |
| `echo` | 実際の C678 再開の返却要素と一致（`echo_actual_ground_display`）。 |
| `strip`／`strip2` | 実際の C691 の各主代替と全結果で一致。両者は同じコードに読まれる。 |
| `both` | `audited_both_models`：実際の C691 の一主代替、全宣言的結果、自動読戻しが一致。捕捉行を共有しつつ、二つの局所の結果値・行、二つの未使用引数のスロットを別々に割り当てる。 |

I-145 の前段も維持・強化：生成済みの名前が範囲外の捕捉に化けないこと（`closed_visited_bound`、`checked_can_never_hide_slot`）、任意の対象 data 構文の全結果を実 ledger／実保留と合わせる `data_visit_exact`、`actual_deferred_data_readback`、保存した frame の名前付けと適用を連結する `fresh_variable_application` を検証した。

## 入口の固定はまだ行わない

- **新しい外側入口、(a)–(c)、最終 `F′` は未固定。3 周の期限は未開始。** 8 対照での exactness は任意の候補内入力の完全性・主型性・拒否健全性ではない。
- 高階の初回 builder に対し、`let bad = \u -> 1 (); f ()`（外側は `\f`）で使われない不正な閉包を落とす誤りをカーネルで再現した。`original_closure_drop_was_unsound` は旧内部試作にコードが出る一方、宣言的結果が一つもないことを両方確認。新しい `auditedDisplay` は閉包の未検査義務を持ち回し、実体を検査できた場合だけ消す。この負例は未選択、`both` は同じまま、未使用の定数ラムダは検査して通る。
- **最初の残り：** `broad_candidate_still_not_total`。 `\f -> let unused = \g -> g (); f ()` は `CandidateF` 内で実際に型が付くが、現在の内部 reader は閉包を検査済みにできず `none`。元の推論結果をこの理由で型エラーに変更しない。次は `local_call_abstraction_models`（任意の独立な引数の最小型・任意の結果・即時行に対する局所 callee の exact law）を fresh な内部 binder の要求 ledger に接続し、未使用 RHS の存在義務を外側の捕捉を増やさず閉じる。任意の有限個の要求は `finite_local_call_saturation` で同じ捕捉行を共有しながら独立な結果を持てる。次に ground の宣言・handler の特別でない全モデル比較、高階の保存・再具体化と拒否の一般証明をつなぐ。局所型の relay request は `authored_relay_request` を使える。
- owner に先取り確認が必要な設計判断はない。形状別の救済や新しい公開構文を作らず、未解決の場合は元の残余・実返却を保つ。質問ノートなし。

## 検証と反映

公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) の `lean -j 1 --trust=0 -DwarningAsError=true`。対象を依存順に focused 構築。公開後、固定 SHA からソースを別パスに取り直し、差分名・バイト列・Git blob を照合して再演した。新規 Yulang モジュール 49、独立監査10と中央登録用 focused 監査1、302 公理照会、35実行ガード。許容公理のみ。途中の一般 lemma のコンパイルエラーは修正後に再演。全 Lake build、`verify-lean.sh` 全体、Rust、CI、公開表示の標準文字列は未検証。使用量の上限は不明。

```text
A b4a9fb0df7250da382fb3973b06d714bfbda17bb  module=7 audit=1 readback=12 PASS
B 3db8b01cc937d7a35f243afbab3ec1f08fca6a71  module=6 audit=1 readback=9 PASS
C 58e4463745dc3e61499ac52df8da3a54378aea91  module=6 audit=1 readback=9 PASS
D acc1fec8f1a222506519d27cd83c89b50b2b1405  module=9 audit=1 readback=14 PASS
E 46c36558ed4dc2d29da0133b529bcc996b731c51  module=7 audit=1 readback=11 PASS
F 4eaf532eb735283280794ecf920b4fba4c2c9df3  module=4 audit=1 readback=7 PASS
G e2458c7346f358da3d1ec289134729baffe95f7e  module=4 audit=1 readback=9 PASS
H 856cfcdd3a79033fb8a5570ef18a04ae65c8d726  module=2 audit=1 readback=6 PASS
I b0388ead73e62820009fca2889b5b121b40927a3  module=3 audit=2 readback=9 PASS
J 4f945e2b04d9d94805b14119bc9434c8c0fe57e5  module=1 audit=1 readback=4 PASS
```

反映した成果ファイル 81 個（報告と心拍を除く）。全ファイルは固定 4f945e2b04d9d94805b14119bc9434c8c0fe57e5 の SHA／mode(100644) を照合。Yulang.lean a59f3bc947cd1cd4338d74ac6e6e33d4536d0960、Audit.lean d335e1b80a61a66fbb1acfb215f74c26c221fc6a。別の空の C698 用 olean ディレクトリでも48対象と10監査を依存順に作り直し、最後の有限呼出し補題1本と監査1本も同じ場所で追加再演。
