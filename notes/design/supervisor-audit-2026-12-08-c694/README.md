# C694 独立監査 — I-144 の断片と実返却

監査日 2026-12-08。監督指示は `integration/m1-final` の `81f3d9ce9f8682460bb8637e7a3661f1582c8533` にある I-144。GitHub から新規 clone し、監査の親を detached checkout、`work/dots-main` の取得時の先端 `44e7ac7b3c043f155067af32fe118e7be0986bbe` を別の detached worktree に置いた。対象は C690–C694。C694 のソース集約は `b59e1ea06e1de1b28ccd1584ee7ae1ad3949349d`、周報は `0a0acb2e59bcd1718b4a89af0ea8f96b599953a0`。後続の C695 は判定に含めない。 [I-144](../../plan/dots-inbox.md#L1814-L1836) · [決定1–5](../../../spec/10-inference-core.md#L921-L979) · [C687 独立監査](../supervisor-audit-2026-12-08-c687/README.md) · [C694 周報][r694]

**判定。I-144 の (a)・(b) は未達、(c) の拒否健全性は成立。** C690–C693 の固定版に各一組の反証がある。C694 の固定命題は C693 の返却値との等式であり、F 全域の (a)・(b) は固定されていない。I-145 では F を構文で狭め、同じ入口に対する (a)–(c) を一度固定して期限まで追う案を勧める。

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. F の独立性と境界 | Partial | 判定は入力構文だけ。継続の直接持ち出しや default は除外するが、record の presence を分ける分岐、正負に局所型が現れる handler、両端検査に失敗する入れ子は F 内。 [定義][f] · [対照](Probes.lean) · [入れ子](Nested.lean) |
| 2. 固定と反証 | Partial | 5 固定コミットと先行成果は維持。うち (a)–(c) の固定は 4 回、(a)・(b) の実入口の反証は 4 組。C692 では固定と証明・反証が同一コミット。C694 の固定は別目的。 [固定履歴](#固定と反証) |
| 3. (c) 拒否の健全性 | Pass | C693 の最新の固定 (c) と C694 の等式経路・Mixed で F を仮定せずに成立。C689 の和を持つ入力と `echo` の改変を確認。 [独立対照](Probes.lean) |
| 4. C693 の all-family | Partial | 現行 family 入力種別全体への宣言的 exactness は成立。署名と環境の範囲が限られ、返却は意味論的な条件付き scheme。公開可能な解の決定・読戻しは未証明。 [命題][family] · [ガード][packet] |
| 5. supported と探索 | Partial | 判定は構文的な証明書生成。自然な正例が複数あり、予算不足から拒否しない。型のある F 内で未対応の handler が残り、探索の安定性は探索集合上の定理。 [対照](Probes.lean) · [Mixed][mixed] · [探索][search] |
| 6. 軌跡と範囲 | Partial | family と let で合成的規則が増えた。handler の対応範囲は形状・極性・投影別の追加入口と認識器に依存する。各周報は F 全域の完了を主張していない。 [集計](#軌跡と範囲) |
| 7. 厳格再演と公理 | Pass | Lean 4.35.0 の focused build と専用監査 19 本を再演。公理照会 789 件と独立プローブ 10 件に許容外の公理なし。 [再現](#再現) |

## 命題と依存の追跡

### F の構文と三つの境界

`F i` は `test i = true`。`test` は ground か family を振り分ける。ground は宣言・外部束縛の `TyTerm` と AST を検査する。型注釈検査は型構成子を再帰し、矢印の行は判定に使わない。family は空の束縛スタックから同じ AST 検査を走らせ、同じ宣言 ID を書いた表の各対に同じ中心を要求する。`expr` は変数の添字と binder の種別、要求・handler の宣言表の添字、構成子と子式を検査する。`labels` は `emptyRecord` で終わる構築列とラベルの重複を調べる。依存する実行定義はリスト走査、添字比較、Bool の合成などで閉じる。`I143OuterSymbolic689` の import は `SymbolicEntry.Input` の型を供給する。そこから `infer`、`discover`、正規化、旧入口、solver、残余への呼び出しは生じない。 `Input.Admissible`（署名 well-kinded とキー一意）は ground の別の前提。 [F][f] · [C690 設計][fdesign] · [family 入力][symbolic] · [spec §4.3・§4.7b–4.8](../../../spec/04-types.md) · [§10.2・§10.5・§10.11](../../../spec/10-inference-core.md)

| 境界 | F の入口で検査するもの | 判定 |
| --- | --- | --- |
| C685 の閉じた handler 最小型 | 継続変数は直接の関数位置だけ。ground の署名に明示した型 union/intersection を除外。 | C685 の実 AST は継続を返し、署名にも内部 union を持つので F 外。 `k x` を含むラムダや、正負の署名を持つペイロードの持ち出しは許す。eta 展開 `\v -> k v` も直接の継続持ち出し検査を通る。 |
| C686 の二行非交差 | 行を観測するフィルタはなく、明示した union 型注釈を除外。 | C686 の証明は手組みの packed 原子に対するもの。その原子を入力として直接与える F の構成子はなく、同じ原子を生成する名前解決済み AST も監査範囲に見つからなかった。分岐・関数値・開いた潜在行を許すので、F が派生する非交差制約を一律に排除する証明もない。 |
| C683/C686 の required/optional | 重複しない閉じた record spine に限り、default、明示した presence 用内部型を除外。 `field` の受け手は一般の F の式。 | `my choose(c) = if c: { x: true } else: {}` は F 内。二枝は閉じていても結果の union では必須と任意の観測が分かれる。C686 の open-spread/default の直接対照はこの入力語彙の外。|

C685 の `no_closed_handler_term` は現在の閉じた `TyTerm Empty` の否定、C686 の否定は指定した行節への射影、C683 の否定は平坦化した record 表に対するもの。 `choose` の union は §4.7b と §7.4b の既存の型で保持できる。F 内の `\x -> x` には単一の最小 computation が存在しないことも証明済みだが、一般化された scheme にはその単一最小値を要求しない。監査対象に、F 内で既存の公開型・scheme **全体**が表現できないと証明された最小型は見つからなかった。具体的な失敗は、閉じた一項、平坦な profile、固定代表という表現または証明方法に対するもの。F を変えずに (a)・(b) を主張するには、現行 scheme への読戻しを含む新しい証明が要る。 [C687 の境界監査](../supervisor-audit-2026-12-08-c687/README.md#L90-L133) · [恒等関数の最小型の否定][identity] · [表示 §7.4b](../../../spec/07-display.md#L117-L131)

### 固定と反証

| 周・コミット | 固定入口 | (a)・(b) のカーネル上の反証 | (c) |
| --- | --- | --- | --- |
| C690 `d01c91e15` | `EntryPoint.run` | 実入口は family の `()` を F 内・型付け可能なまま保留し、返却が空。さらに `send true` は Bool 中心で型があり Int 中心では全結果に型がなく、割当てに依らない `Scheme.Params` を持つ**任意の入口**の (a)・(b) を反証。 | `fixed_rejection_safe`。 |
| C691 `811eaf101` | `C691.run` | family の `\x -> x` の実返却が元の保留で空。型付けを明示し、`fixed_exact_coverage_gap`・`fixed_principal_coverage_gap` が固定入口を反証。 | `fixed_rejection`。 |
| C692 `7c51cc2a4` | `C692.Outer.run` | 多相の局所関数を値として組に入れると、独立型付けがあるのに固定入口が保留。 `PolyControls.fixed_exact_refuted`・`fixed_principal_refuted`。Int/Bool で `id` を呼ぶ回復は別の正例。 | `Outer.safe`。 |
| C693 `247cfbd5f` | `Structural.candidate` | `g = \x -> { x: f x }` 型の捕捉ラムダを含む対照。構築の末尾は閉じている。全中心で型を持ち、元の residual を保持して実返却は空。 `RecordGap.refute_exact`・`refute_principal`。 | `Structural.safe`。 |
| C694 `6469d5bbb` | `frozenGround` | 固定は `FrozenEquality` 一件。任意の ground 入力・任意の正の証拠を供給する関数について C693 Plus の **View 全体**と等しいことを `frozen_equality` が証明。全 F の (a)・(b) はこの固定の項目にない。 | `View.rejects` の一般補題と等式から保存。 |

各反証で、F 所属・入力の適格性・独立型付け・固定入口の実返却を照合した。C690 の `send true` は返却型の設計に対する反証であり、実返却が空という別の対照は `()`。C692 の後段の `g = \x -> (f x, x)` は `AliasEntry` の追加の穴で、同じ周の `SavedPreview` はその例を回復する。そこで別の open variant が保留になり、C693 の `Structural` が variant を回復した後に record で止まる。件数は固定 **5**、I-144 の三命題の組 **4**、固定入口に対する否定 **8 命題（4 組）**。C690 には任意入口の否定が別に 2 件あり、固定外の試作にも反例がある。 [C690 反証][c690gap] · [返却型の反証][valuation] · [C691 反証][c691gap] · [C692 反証][c692gap] · [別入口の穴][alias] · [C693 反証][c693gap] · [C694 等式][freeze694]

固定コミットの Lean ファイルと固定設計ノートは取得した先端まで履歴差分なし。C689 周報から C694 周報まで、既存ファイルの差分は三つの集約への追記と heartbeat。C675/C677/C678 の固定判断・証明・反証も保持されている。I-144 §3 は先に入口・量化子を固定することを求め、§7 はその周を起点に期限を置く。同一周の反証は早期の成否報告として有効。C690・C691・C693 は固定と後続の反証コミットを区別できる。C692 で固定と結果が一緒に追加された履歴からは、§3 の順を独立に確認できない。C690 を起点とする 3 周目は C692 で、その時点の成否は (a)・(b) 偽、(c) 証明済み。後続の名前でこの期限を繰り延べる根拠は §7 にない。C694 を新しい三命題の期限の起点にする根拠もない。固定済みの反証そのものは正当で、問題は別入口の連続追加を一つの期限付き全 F の仕事として扱う点にある。 [I-144 §1・§3・§7](../../plan/dots-inbox.md#L1818-L1836) · [C690 周報][r690] · [C691 周報][r691] · [C692 周報][r692] · [C693 周報][r693]

### 拒否と残余

最新の固定 (c) は `Structural.FixedRejection`。任意の `s,n,i` と `Admissible i` について、`candidate i` が拒否なら任意の `Valuation i` と `Computation` で `¬ Typed i v out`。`Structural.safe` の証明は実際には `Admissible` も使わない。C694 の ground の固定は等式だけだが、`GroundSchema.rejects_safe` を直接適用すれば任意の `probe` に対して同じ否定が得られる。全 `Program` を取る `Mixed.rejects_sound` も F と admissibility の前提なし。 [C693 固定][fixed693] · [C693 証明][safe693] · [C694 独立補題](Probes.lean) · [Mixed][mixed]

C689 の内部署名 `unit → (bool | int)` は、操作 arm が `true` を継続に渡すので宣言的に型が付く。旧 C677 `infer` は拒否し、I-144 ではこの署名が F 外になって、最新固定入口も拒否せず代替ゼロを返す。入口は保存した元の残余へ戻る。結果を Bool 単体に替えた対照は拒否しない。独自改変は `echo` の操作 arm を `x, k -> () x` にし、要求・署名・通常 arm は同じにした。F は真のまま、最新固定入口で拒否。C693 の別の断片外対照は `protect` を含む family で、型付けと元の残余のモデル同値を持つ。 [旧和の導出][union] · [AST と実返却](Probes.lean) · [断片外対照][structcontrols]

### C693 の all-family 定理

`actual_all_family_exact` は任意の `i : SymbolicEntry.Input n` と `F (.family i)` の下、任意の `v : Fin n → Common.Ty` と値・行の対 `out` について、`Typed (.family i) v out` と実 `run` から返る plan の上方閉包への所属を同値にする。`actual_all_family_principal` は実返却から一つを選び、その同値を全 `v,out` に同時に示す。型付け可能性、solver 成功、`supported`、割当ての入力を要求しない。`covers` で `compile` の成功が構文条件から出る。型付け可能性なしで存在する scheme は空の意味を持てる。 [定理][family] · [独立対照](Probes.lean)

- **入力種別の限定。** family は `Resolved 1`、空の外部環境、`Ref n` の表だけ。`fromFamily` は任意の表エントリを `() → α_{`center`}`、private locals 0、追加 head なしで解釈する。family の AST 全構成子の被覆は本物だが、この語彙は、例えば局所量化を持つ `echo : 'a -> 'a` や引数にも family 型を使う任意の署名、効果付き外部束縛を含まない。ground 側の局所量化や任意の scope への一般化とは別の結果。 [入力][symbolic] · [署名][signature]
- **判断の独立性。** `Typed` の ground は C677 の `Declarative`。family は C677 と同じ `CommonEffectRecursiveSource.Typing` を、family 表の意味的署名と空の環境で呼ぶ。 `root_model` は `from_family_semantics` で署名の意味を同一視してから、合成した packet の `exact` を使う。制約生成器に定義を委ねていない。 [Typed][typed] · [C677][c677] · [接続][family]
- **ガードの強さ。** `Packet.check : … → Param → Prop` は抽象インターフェースだが、実 `compile` は構文ごとにガードを構成する。適用は引数型・行の包含、let は保存した環境と RHS の純粋性、request は引数の `Common.Subtype` を合成する。 `Params v := {w // p.check v () w}` の証明を渡して初めて `instantiate` できる。 `Common.Row` は任意の `Occurrence → Prop`、部分型は全観測深さで定義される。一般の計算型を取るガードの実行可能な決定器も、述語を既存の公開 scheme に読む手続きも定理にない。例えば任意の `P : Prop` を返す行の空行への包含は `¬ P` と同値。これは意味領域の検査を一様な有限 Bool 検査として数えられない具体例。 [Packet][packet] · [適用][genericdata] · [let][genericbind] · [意味領域][common] · [行の補題](Probes.lean)
- **実返却と完了のギャップ。** F 内の family `1 ()` にも、実入口が plan を一つ返し、全具体化が不可能であることをカーネルで確認した。 `Scheme` の型だけなら `Params v := {out // Typed i v out}` という自明な scheme も記述できる。実コンパイラはこの自明な scheme を返す方式には依存せず、構文から witness とガードを組み立てる。それでも計算された plan の存在は、決定1の検査済み公開返却と同じ保証を与えない。F なら入力から直接 `compile` するため、実入口が返した保留を受ける経路という §3(a) の要件もこの定理からは出ない。 [独自補題](Probes.lean) · [実入口][family] · [I-144 §3(a)](../../plan/dots-inbox.md#L1822-L1826)

### supported と有限代表

C693 Plus は `supportedHandlers (schema declarations) body`。各 handler の宣言上の局所型変数の数か、`discoverPlus` が返す arm の移送証明書を調べる。C694 Mixed は同じ構造走査で `discoverMixed` を使い、`RelayScope.allows`、局所変数の極性、署名の `structurallyIncluded` を調べる。いずれも名前解決済みの AST と宣言だけを入力にし、`infer` の出力、旧入口の成功、探索結果を membership に使わない。旧入口の拒否は **実入口の分岐**に使う。`generated` が `F ∩ supported` から構造コンパイルの成功を示し、`actual_exact` と、型付け可能性を別に仮定した `actual_principal` が guard の意味を証明する。それぞれ ground とこの support 条件までの保証。 [Plus][plus] · [Plus の検査][support] · [Mixed の認識器][mixedcert] · [Mixed][mixed]

実行表の `plans` は返却 plan の数。意味の対照は C692 の同一 `id` の Int/Bool 使用、`both` の捕捉行共有と局所行の個別具体化、`one` の即時行弱化、`strip/strip2` の純粋な条件でのモデル同値で別に確認した。 [実行プローブ](Probes.lean) · [C691 周報][r691] · [C692 周報][r692] · [strip の独立同値][strip]

| ground 対照 | F | Plus / Mixed support | Mixed の返却 |
| --- | --- | --- | --- |
| 多相 `id`、field、record 分岐、variant | 真 | 真 / 真 | 各 1 plan |
| 継続を呼ぶ `echo`、Bool 単体の内部署名 | 真 | 真 / 真 | 各 1 plan |
| `both` | 真 | 真 / 真 | 一つの実 plan が全捕捉行の witness を覆う。実行は時間切れ |
| `one`、`strip`、`strip2`、異なる組の射影を使う分岐 | 真 | 真 / 真 | 各 1 plan |
| 生 payload と `k x` の組 | 真 | 偽 / 真 | 1 plan |
| 不変 pair handler | 真 | 偽 / 偽 | 旧入口へ戻る。実行は時間切れ |
| 内部和の C689 対照、重複フィールド | 偽 | 真 / 真 | 代替ゼロ、拒否なし |
| `echo` の `() x` 改変 | 真 | 真 / 真 | 代替ゼロ、拒否 |

C694 は候補集合に AST・署名の閉部分項、ペイロードの部分項、極値などを有限に入れる。局所変数数の上限 `cut` と試行予算 `credit` があり、失敗した後続計算から前の割当てへ戻る。`actual_search_entire_view` が任意の予算で旧 View との等式を示す。Mixed の追加経路でも、正の証拠がなければ旧拒否を保持するか guard 付き packet を返し、新しい拒否を生成しない。有限の予算で安定するのはこの列挙についてであり、残余の全意味モデルの中から解を必ず見つけるという定理ではない。 [探索の正の証拠][search] · [探索の安定][total] · [Mixed][mixed]

## 指摘と反例

1. **F は一代表の実装より広い。** `act save` の署名 `our stash: ('a, 'a -> ()) -> ()` を呼び、操作 arm が payload をそのまま返す。 `RepresentativeObstruction.input` は F 内で型付け可能。 `E(X) = (X, X → Unit)` の型比較 `E(X) ≤ E(Y)` は `X ≤ Y ∧ Y ≤ X` を要求する。全割当てから一つへの移送では Top と Bottom の両方を取ると矛盾する。 `Mixed.supported` は偽で、旧入口へフォールバックする。積の座標ごとの最大を取る複数代表を用いれば、この一例の共通上界は回復できる。 [反証と実 AST][rep] · [積のカバー][finite] · [独立プローブ](Probes.lean)
2. **二代表の法則は矢印の入れ子で一般化できない。** `A(X) = X → Unit`、`T(X) = A(A(E(X)))` とする。同じ純粋行での矢印の union は、領域の meet と結果の join でまとめられる。C694 の `ArrowPilot` は領域と結果にそれぞれ極値が得られる場合にこの法則を使う。 `T(Top) | T(Bottom)` に対する共通目標を二端点の payload arm が満たしても、Bool の arm は満たさない。監査では、その arm を payload に純粋な定数ラムダを送る実 handler に組み込み、F 所属、型付け可能性、二端点から得た目標での全 handler の型付け不能を確認した。任意の有限集合の否定や、既存 scheme による最小型表現の否定まではこの対照から出ない。 [矢印の条件][arrow] · [C694 入れ子設計][nesteddesign] · [再演と全式の対照](Nested.lean)
3. **公開の完了までのギャップ。** 記号 `send true` の Bool と Int 世界は、同じ program に対し解ありと解なしを与える。C691 の割当て依存パラメータは C690 の反証を解消する。C693 の `1 ()` の空ガードは、plan 生成と、実返却の具体化の検査完了をさらに分ける必要を示す。固定 (a) の残余受け渡し・公開読戻しを含む主張にはその接続の証明が要る。 [C690 の反証][valuation] · [C693 の空ガード](Probes.lean) · [仕様の決定1・3](../../../spec/10-inference-core.md#L925-L961)
4. **回復が合成に閉じる範囲。** `g = \x -> f x` は C692 の転送ラムダ認識に入り、`g = \x -> (f x, x)` は同じ入口で保留。閉じた record spine の `g = \x -> { x: f x }` は C693 の固定入口でも同じ問題を示し、別の構造コンパイラで対応する。C694 の `k x` と生の `x` を同時に使う arm の移送はより一般的だが、別の引数を継続に渡す F 内の well-typed 対照を拾わない。 [C692 の穴][alias] · [C693 の反証][c693gap] · [C694 の除外対照][mixedcontrols]

## 軌跡と範囲

C687 と同じく、名前解決済み入力から独立に呼べる外側の返却または preview を数えた。旧入口の略記、共通の helper、呼び出し側が既に得た packet/割当てを要求する validator、入力語彙を定める F、既存の正規化・型チェックのみを再利用する箇所は除いた。認識器は新規入口側に接続した未対応構文を見分ける段で数え、同じ段の AST 構成子・枝・型の向きは重複させない。C694 の `frozenGround` とその実探索による具体化 `runGroundSearch` は一段とした。

| 周 | 入口 | 認識器 | 数えた範囲 |
| --- | ---: | ---: | --- |
| C690 | 1 | 0 | `EntryPoint.run`。残余の構造コンパイラと有限割当て検査はこの固定入口に未接続。 |
| C691 | 5 | 4 | `run`、Lexical、Composed、ClosedLambda、BoundLambda。 `run` は C690 の残余コンパイラを流用。新段は操作なし、合成 code、閉じた λ、束縛を追う λ。 |
| C692 | 5 | 4 | Outer、Escape、FamilyReplay、AliasEntry、SavedPreview。認識は一般化した局所呼出し、関数値の返却、転送ラムダ、異種の保存 slot。FamilyReplay は元の保留の持ち替え。 |
| C693 | 4 | 3 | Structural、GenericFamily、GroundSchema、Plus。variant 固定候補、構造コンパイラと局所なし handler の段、private handler 証明書の段。family と ground の構造コンパイラは共用。 |
| C694 | 4 | 4 | 凍結等式の探索、Mixed、FinitePreview、ArrowPilot。正の証拠の探索、結び付いた継続の証明書、積・投影の有限カバー、矢印の極値検査。 |
| 計 | **19** | **15** | 監査対象では新規 `lean/Yulang` モジュール 206 件（周別 29、43、47、35、52）。 |

構造コンパイル、捕捉を保つ合成、正の証明書の再利用は有効な一般化。固定入口を超えた回復で増えた型付き返却も実績に数えられる。一方、外側の ground handler の入口は、極性・投影・特定の継続呼び出し条件の追加によって増える。C694 の等式は最適化を認証し、前段の coverage を増やさない。 I-144 §1 の停止方針に照らし、次の新しい形への認識器は凍結した (a)–(c) に必要な構造規則として位置づけるべき。周報は条件付き範囲、試作、予算の実測をおおむね明示している。「all-family」は該当 Lean 種別内で正確で、公開 scheme の決定まで含む読みには上の限定が必要。仕様、parser、Rust は C690–C694 で変更されていない。 [周報 C690][r690] · [C691][r691] · [C692][r692] · [C693][r693] · [C694][r694]

## 再現

```bash
bash notes/design/supervisor-audit-2026-12-08-c694/replay.sh \
  /home/momota1029/yulang-c694-audit-2026-12-08-dots
```

Lean 4.35.0（`eb6cafb`）。新規 worktree の依存を `LEAN_NUM_THREADS=1 lake --no-ansi build --wfail` で focused build（838 jobs、パッケージの `moreLeanArgs` は `--trust=0`）。下表の 19 本と二つの独立プローブを `lake env lean -j 1 --trust=0 -DwarningAsError=true` で検査した。公理なし、または `propext`、`Classical.choice`、`Quot.sound` のみ。追加 Lean 225 ソースを走査し、禁止の証明省略や追加公理の宣言がないことも確認した。 [再演スクリプト](replay.sh) · [再演出力](verification.txt)

| 周 | 専用 Audit | 公理照会 | 実行ガード |
| --- | ---: | ---: | ---: |
| C690 | 3 | 75 | 29 |
| C691 | 3 | 247 | 23 |
| C692 | 5 | 221 | 15 |
| C693 | 3 | 104 | 16 |
| C694 | 5 | 142 | 57 |
| 計 | 19 | 789 | 140 |

`Probes.lean` の公理照会は 6 件。`Nested.lean` は周報別置きのコードの 2 件と、独立に追加した全 handler の 2 件。現在の Lean worktree は GitHub で取得した先端。C694 公開時の依存・監査ファイル、および C690–C694 の固定ファイルと設計ノートに後続変更がないことを照合した。

`Mixed.run 4 50` の `both` と不変 pair handler の実行は、それぞれ単独で 45 秒と 35 秒の上限に達した。分割前の対照一括実行も旧 `GroundClosure.packet` から `CommonEffectClauseSplit.prepare` に至る Lean インタプリタの深い再帰例外で終了した。 `both` については、最新の実返却への所属と全捕捉行の witness を Lean の定理として確認し、旧 C691 の実行対照は二候補を返した。不変 pair handler では F 所属・型付け可能性・support 偽・旧入口へ戻る定理までを確認した。後者の最終 plan 数は未観測。時間切れと再帰例外を拒否や代替ゼロの証拠には使っていない。 [対照](Probes.lean) · [旧入口へ戻る定理][rep]

```bash
# dot worktree の lean/ から、~ に新規 clone を作った場合
probe_dir="$HOME/yulang-c694-audit-2026-12-08/notes/design/supervisor-audit-2026-12-08-c694"
timeout 45 lake env lean -j 1 --trust=0 -DwarningAsError=true --run "$probe_dir/Probes.lean" both
timeout 35 lake env lean -j 1 --trust=0 -DwarningAsError=true --run "$probe_dir/Probes.lean" 'invariant pair handler'
```

検証範囲は focused build、上記の証明と対照。全 Lake ターゲット、全体の `Audit.lean`、Rust、CI、Yulang2 実機、表面コードからの名前解決済み AST 生成は未検証。

## 方向の提案

**I-145 は (i) を推奨する。** F を狭める前に、型の極性と arm の binder 使用を追う構文規則を固定し、必須対照の所属を Lean で確かめる。その後は一つの外側入口、実際の保留とその再開、既存の公開 scheme への読戻しを取り、(a)–(c) を同じ固定に載せる。3 周目の期限報告まで再固定しない。偽なら最初の偽の義務とカーネル反例、未証明なら最初の残存義務を報告する。

| 方向 | 費用と得られる定理 | owner の意味論判断 |
| --- | --- | --- |
| **(i) F を狭める** | 中。操作局所変数が同じ arm の公開される値・継続の引数の正負両方向へ流れる形と、その入れ子を、署名の極性と binder の構文で制限する。例えば局所の値が継続への引数だけに出る relay の規則で `echo` を残す。外側で量化する family 中心は private locals と分けて `send` を残す。 `both` の高階性に一律の禁止をかけない。通常 record/variant・多相 let・`strip`・`one` も所属対照にする。得るべき定理は狭い F の全許容入力への exactness と主 scheme、および全許容入力での拒否健全性と断片外の厳密保留。 | 要らない。断片の選択は監督の到達範囲で、断片外の言語判断は仕様どおり維持。 |
| **(ii) F を保ち有限カバーを続ける** | 大。積・純粋矢印の有限カバー、実代表での arm 検査と行の共通上界、実残余からの受け渡しを一般に結ぶ必要がある。得られている定理は `F ∩ supported` の条件付き plan exactness と、別 preview での局所カバー。F 全域には、入れ子でも閉じるカバーか、既存の表現で検査・読戻し可能な別の証明が要る。今回の二端点例に個別の三番目のサンプルを足してもその義務は閉じない。 | 内部のカバーには要らない。公開 scheme の構文を増やす方向は I-144 で保留されている。 |
| **(iii) 先に残余プロトコルを閉じる** | 小〜中。入口が実際に返した `deferred` を受け取る一つの再開で、全入力について残余のモデル保存、検査済み代替の健全性、拒否健全性を固定する。公開読戻しを確認できる小断片だけに (a)・(b) を別の期限で課す。全 F での主型性はこの先の義務として残る。現状のガードを内部結果として用いることで C693 の合成定理と接続できる。 | 要らない。決定1・2の残余と外側解決、決定5の公開読戻しをそのまま使う。 |

**I-145 で owner に確認を要する意味論上の新問はない。** `echo::echo x, k -> k x` の保留、`send` の記号的中心、`both` の捕捉、`one` の弱化には §10.26.5 に答えがある。前回の二行非交差を公開する選択も、今回の範囲では I-144 §5 が内部の検査制約に留める方針を指定している。 [決定1–5](../../../spec/10-inference-core.md#L921-L979) · [I-144 §5](../../plan/dots-inbox.md#L1832-L1834)

[alias]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144AliasBoundaryC692.lean
[arrow]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144ArrowPilotC694.lean
[c677]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I142ResolvedCore677.lean
[c690gap]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144ActualGapC690.lean
[c691gap]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144OuterBoundaryC691.lean
[c692gap]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144PolyControlsC692.lean
[c693gap]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144StructuralRecordGapC693.lean
[common]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/Common.lean
[f]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144FragmentC690.lean
[family]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144FamilyFrontC693.lean
[fdesign]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/design/i144-c690-frozen-fragment.md
[finite]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144ObservedProductCoverC694.lean
[fixed693]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144StructuralC693.lean
[freeze694]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144PositiveFrontContractC694.lean
[genericbind]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144GenericBindC693.lean
[genericdata]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144GenericDataC693.lean
[identity]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144GeneralizedCaptureC691.lean
[mixed]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144MixedGroundFrontC694.lean
[mixedcert]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144MixedPrivateCertC694.lean
[mixedcontrols]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144MixedGroundControlsC694.lean
[nesteddesign]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/design/i144-c694-nested-endpoints-probe.md
[packet]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144GenericFamilyC693.lean
[plus]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144GroundPlusFrontC693.lean
[r690]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/handoff/dots-cycle-690.md
[r691]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/handoff/dots-cycle-691.md
[r692]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/handoff/dots-cycle-692.md
[r693]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/handoff/dots-cycle-693.md
[r694]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/notes/handoff/dots-cycle-694.md
[rep]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144SingleRepresentativeObstructionC694.lean
[safe693]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144StructuralProofC693.lean
[search]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144PositiveBacktrackC694.lean
[signature]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144ClosedSignatureC693.lean
[strip]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I143StripModels689.lean
[structcontrols]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144StructuralControlsC693.lean
[support]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144FamilyCompilePlusC693.lean
[symbolic]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I143SymbolicEntry689.lean
[total]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144FinitePositiveC694.lean
[typed]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144OutputC690.lean
[union]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I143MinimalUnionCounterexample689.lean
[valuation]: https://github.com/momota1029/yulang/blob/0a0acb2e59bcd1718b4a89af0ea8f96b599953a0/lean/Yulang/I144ValuationObstructionC690.lean
