# dots-main cycle 702 / I-146

UTC start: 2026-12-08T11:26:49.362Z; sealed: 2026-12-08T12:16:53.669Z; elapsed: 50.07 min.
25分では、条件式と字句捕捉の検証に加えてレコードの幅制約・多相の持ち出し・独立再現までは収まらなかった。統合版 `integration/m1-final` `b228e55bd25be919d3370601ae44842981ff00a5` の常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb` と inbox `e53f20bfdfd3d95e4489bafed320c1e25060b76b` を開始・最終反映前に読み直した。STOP なし。凍結された以前の定義と反例はそのまま。書き込みは `work/dots-main` のみ。最新コード [`c2058b335ce9a4cf66c7ca0a1d2390fb982bb454`](https://github.com/momota1029/yulang/commit/c2058b335ce9a4cf66c7ca0a1d2390fb982bb454)。

## 1. 計算された条件と実際の読戻し（健全性・完全性、作用域の補助）

- `actual_computed_guard_returns_every_and_only_typed_result`: C701 で返らなかった `\f -> f (if f () then f else f)` について、実際の branch が最初の呼出しの結果番号だけを記録する。返した一つの検査済み型を具体化し subsumption を適用して得られる結果全体が、宣言的結果全体に一致。実行版が残した重複行は、任意の型・行割当てで既存の簡約モデルと等しい。
- `any_computed_guard_chain_returns_one_exact_checked_scheme`: すべての scope、有限の任意のリテラル列で、枝が保持する引数を返す連鎖の各条件は `f literal`。実走査が割り当てる結果を順に Bool に絞り、最後の返値を絞らない。全ての宣言的値型・行が、実際の一つの返却と相互に一致する。
- `boolean_condition_iff_every_named_bound`: すべての生成済み値式と任意の割当てについて、公開済みの結果名・Bool・Bottom・和に対し構造的な収集が成功したなら、値全体が Bool 以下であることと列挙したすべての所有結果が Bool 以下であることが同値。和の両枝を記録する。未対応の式はこの内部試行では返さない。以前は実残余だった `if (if f () then f true else f 0) then f else f` 型の三条件は、任意の三リテラルと scope で `one_compound_checked_scheme_covers_all_ordinary_results` を満たす。以前の保留と新しい実返却の結果集合も `formerly_deferred_compound_guard_has_one_exact_actual_return` で比較した。
- `actual_guard_walk_invariants`, `actual_compound_scope`: 初期の登録済み番号、所有者、作用域が正しい任意の成功走査について、古い outward/local ledger と条件の接頭辞を保持。クロージャを閉じても既発行の結果番号は変わらない。局所仮引数を呼出し結果に取り違えない。仮の let 検証で条件が増えたときはその状態を採用せず、実際の使用で一度だけ記録したことを検査。
- `boolean_elimination_is_exact_for_models_of_any_printable_code`: 任意の有限条件・scope・既存公開構文で、値への Bool 交差を同時に代入したコードの上側モデルは、記録した元の条件を満たす割当てでの上側モデルに一致。任意の式の即時行も同じ。局所関数を渡す／一度 let に保存して渡す対照は、任意の条件リテラルで同じ実返却が全型付け結果を表す。

## 2. 記号的なレコードの構築・持ち出し（健全性・完全性、断片内の一つの返却）

- `every_symbolic_record_spine_returns_one_actual_checked_scheme` と `any_existing_symbolic_field_returns_one_checked_scheme`: 任意の宣言表・有限フィールド列（各値は C701 の family data）・中心割当て・結果について、通常の既存 visitor と有限 ledger から得た一つの checked scheme が型付けと一致。既存の名前つきフィールド参照を使い、他フィールドが発生させた即時行も落とさない。
- `old_collector_fails_on_the_real_bound_tail`: 前の局所 closer は、後ろの field に仮引数を含む二フィールドのレコードで、既に必ず真である幅制約を局所の未知条件として扱い、元の普通の受け渡しで停止した。`every_dropped_width_check_holds` と `preclose_width_discharge_preserves_every_old_success`: 落とすのは生成済み record 幅の恒真条件だけ。任意の割当てで本文のモデルは不変で、従来の成功では返却コード・枠・仮引数は文字どおり同じ。pass の当該条件だけ除去。旧失敗は保存した。
- `actual_checked_lambda_can_return_any_formal_record_spine`: 一つの仮引数または通常の記号的 data を各欄に置く任意の有限レコードを返すラムダについて、実際の本文から既存形式の公開チェックへ到達し、全中心と全型付け結果で一致。`exact_on_any_successful_one_formal_repair` は独立 DataPlus 規則・本文が既存型構文・実際の一仮引数の成功を前提にする一般の橋で、任意の本文の成功は主張しない。
- `choosing_the_ordinary_close_recovers_every_original_visit`: 一つの closer 引数以外の構文走査を同じにし、旧 hook を選ぶと全 AST・環境・開始番号で旧作動と一致。`record_width_discharge_commutes_with_slot_renaming` と `two_successive_poly_uses_make_distinct_formal_names` で、幅処理と通常の freshening の順を交換できる。捕捉済みの古い名前は動かさない。
- `every_finite_symbolic_record_use_tree_has_one_exact_checked_return`: 任意の宣言表、通常の family data `d`、二つの field 名、`let g = \x -> {a: d, b: x}` の後で `g` 自体を値として出す葉と、リテラルで呼ぶ葉を任意の有限ペア木にする。通常の visitor の割当てを正確に追い、異なる葉の局所番号を分け、任意の中心・値型・行について実際の一つの checked scheme と宣言的型付けの全結果が一致する。（同じ宣言と中心割当てを共有する。異なる使用の局所パラメータは同一視しない。）含まれる二アプリ＋持ち出しの対照は一段ずつ照合した。
- 先に保存した多相の identity を後続のレコード・ラムダが欄の中で呼ぶ追加対照でも、旧訪問が none となるのに対し、実際の新しい訪問は未解決需要 0・次番号 9 を返して公開チェックを通る。これは実行確認であり、この入れ子対照の全モデル同値までは主張しない。

## I-146 の受け入れ条件と次

- §1 注釈付き callback を維持しており、`ActionScope.Proposed` は採用していない。
- §2 C701 の同一マスク callback の head/tail 実保留比較を維持。異なるマスクを混ぜた場合の統合はこの周で未証明。
- §3 普通の分岐、計算された和条件、実 let 捕捉、記号的レコードと有限の多相持ち出しで、既存公開チェッカーを通した新しい合成的証明。これらは共通の checker と各既存の普通の構文走査の部品を使うが、必須対照全体を通る外側の経路にはまだ一本化していない。
- §4–6 最終 `F′`、外側の入口、(a)–(c) を固定していない。三周期限は未開始。次は **捕捉した多相の識別子をレコードの欄で呼ぶ規則**の独立モデルと、今回の実返却を接続する。その後、異なる捕捉マスクと記号的 family を含む同じ受け渡しを確認する。
- 仕様・公開型構文・Rust・名前解決器の信頼境界に変更なし。質問ノートなし、新しい owner 判断なし。Yulang2 の旧監査は record rest の直接使用と名前付きの差・label の対照を照合した。この周は通常の値の構築・幅条件と普通の branch の Lean 証明であり、旧バイナリや Rust は実行していない。同じ挙動だとは主張しない。

## 検証と公開

- Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) で追加 **37 モジュール**。各検証は `lean -j 1 --trust=0 -DwarningAsError=true -o …`、公理監査は同じ厳格オプションで `#print axioms`。作業コピーと GitHub 固定 tree から再取得した別コピーで、各モジュール・監査を通過。追加全モジュールを一つの consumer で import する focused 検査も通った。
- 監査 12 ファイル、121 照会。使った公理は `propext`・`Classical.choice`・`Quot.sound` の範囲、新しい公理・`sorry`・`admit`・`native_decide` なし。全量 Lake build と全体 verify は常設指示に従い実行していない。凍結の `lean/Audit.lean`・`lean/README.md` は変更せず、監査は `lean/Audit/` に追加。
- 報告を追加する前のコード先端を前回終端と比較し、GitHub 差分 56 パス。更新は import 追記と心拍だけ。他は新規ファイル。[独立再検証の記録](c702/verification.md)・[次の接続点](c702/next.md)。 使用量の枠：不明。
- A [`491cb8b5b554`](https://github.com/momota1029/yulang/commit/491cb8b5b554b25ef7b880177b38d57938c63dcf): Lean 3、監査 1、固定treeの読戻し 6 パス。
- B [`1ef320e6d661`](https://github.com/momota1029/yulang/commit/1ef320e6d66149449ae2e625923b54677e6ac722): Lean 2、監査 1、固定treeの読戻し 4 パス。
- C [`676034537699`](https://github.com/momota1029/yulang/commit/676034537699171e382ee60c3648a988aa2c8955): Lean 3、監査 1、固定treeの読戻し 5 パス。
- D [`9e4d9db55770`](https://github.com/momota1029/yulang/commit/9e4d9db55770eb60da9b6beacd16f49df699e071): Lean 4、監査 1、固定treeの読戻し 7 パス。
- E [`d9f5e5db08c1`](https://github.com/momota1029/yulang/commit/d9f5e5db08c1fe153dce73e2fd5c496d5194f4a7): Lean 3、監査 1、固定treeの読戻し 5 パス。
- F [`9d99001e1c97`](https://github.com/momota1029/yulang/commit/9d99001e1c97b4cff5a69feb232b6cd603dec8a8): Lean 5、監査 1、固定treeの読戻し 7 パス。
- G [`2e95ea60c5ab`](https://github.com/momota1029/yulang/commit/2e95ea60c5ab4b436ad9c459c77ef095a58807e7): Lean 3、監査 1、固定treeの読戻し 6 パス。
- H [`0ea502109eeb`](https://github.com/momota1029/yulang/commit/0ea502109eebf97fcd1ae5458e67bf27f549e244): Lean 5、監査 2、固定treeの読戻し 9 パス。
- I [`460a75408bf7`](https://github.com/momota1029/yulang/commit/460a75408bf78089dd2d19874ff9f98f10c6c543): Lean 5、監査 1、固定treeの読戻し 7 パス。
- J [`80f9149ca0ae`](https://github.com/momota1029/yulang/commit/80f9149ca0aef8a665005973409ff3a759c300ab): Lean 3、監査 1、固定treeの読戻し 5 パス。
- K [`c2058b335ce9`](https://github.com/momota1029/yulang/commit/c2058b335ce9a4cf66c7ca0a1d2390fb982bb454): Lean 1、監査 1、固定treeの読戻し 4 パス。
