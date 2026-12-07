# C687 独立監査 — 再開付き型推論の完全性と主型性

監査日 2026-12-08。監督指示は統合 `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1` の I-141〜143。実行ソースは作業枝の C687 封印 `f954678df619679f2d4a7b197b9d86f4f5fd0aa9`、周報はその直後の `021801b14c3382fb2e396181a13f4c65eb755655`。C677〜C687 の周報・設計とソースを照合した。 [監督指示](../../plan/dots-inbox.md#L1773-L1812) · [常設指示](../../plan/dots-standing-orders.md#L68-L76) · [決定1–5](../../../spec/10-inference-core.md#L921-L979) · [C676 監査](../supervisor-audit-2026-12-07-c676/README.md) · [C687 周報][report]

**判定。C677 の健全性と C687 の条件付き同値は成立する。I-143 の任意入力に対する完全性と主型性は未達。** C687 の `covered` は前段を実行して残余を得る検査を含む。真でも代替ゼロの入力があり、宣言的に型付けできて偽の入力もある。監督には、対象断片を前もって定義して一つの外側入口で閉じる案 A を勧める。記号的な family の実装は確定済みの仕様に従い、その断片の拡張として合成的に扱う。

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. C677 健全性 | Pass | 宣言キーの一意性は入力表だけの検査。効果付き外部環境、独立判断、permission・mask の規則と出典、固定 blob、実返却と改変対照を照合。 [固定][c677] · [設計][c677design] · [対照](Probes.lean) |
| 2. C678 固定と反証 | Partial | 固定入口の ground-key 完全性は I-143 §3 の量化を持ち、カーネル上で偽。記号的 family と独立した主型性命題は未固定。凍結と反例は維持。 [契約][c678] · [反証][kernel] |
| 3. C687 条件付き同値 | Pass | 同値の両方向、独立した判断、正例、検査を通る拒否、型付けできる保留例を確認。C676 の対照は21件すべて分類した。重複フィールド変異は C677 で拒否、C687 で検査が偽かつ保留。主型性は候補間の支配条件への帰着。 [最終入口][final] · [主型性の条件][criterion] · [対照](Probes.lean) · [重複フィールド](DuplicateField.lean) |
| 4. 表現上の境界 | Partial | 三つの境界は Lean で確認。C686 周報の行比較の端点を訂正し、packed 原子と source からの生成を区別した。現行仕様は効果注釈と record の presence を既に定めている。 [型項][pole] · [行][rows] · [record][record] |
| 5. 軌跡と範囲 | Partial | 合成に使える一般補題が増え、実際の入口は認識器を追加する方式で拡張された。周報は全域の完成を主張していない。Rust、パーサー、仕様の差分なし。 |
| 6. 厳格ビルドと再演 | Pass | Lean 4.35.0。C677 専用監査2本、C678 のカーネル反証、C687 の21段と focused 監査を厳格設定で再演。C677 と C687 の監査出力は封印済みの出力と一致。 |

## 命題と依存の追跡

### C677 — 固定された健全性

任意の scope 数と `input`、宣言表の `wellKinded` と `(map Declaration.key).Nodup`、任意の `a ∈ (infer input).alternatives`、任意の `a.RParameters` と `a.VParameters` に対し、`Declarative input (a.instantiate rows values)` を結論とする。行パラメータの有限台は前提にない。キー重複の検査は型式を生成する前に行われる。AST の操作位置と行キーを区別し、要求・arm の参照先は宣言位置、残余の減算はその宣言のキーで決める。 `Nodup` は AST の候補、解、外部環境の head の集合に依存しない。 [定義と量化][c677] · [§10.3.1](../../../spec/10-inference-core.md#L44-L54)

`Declarative` は署名構文の解釈、各 `External.value : TyTerm Empty` と `immediate : List Nat` の純粋な解釈、`Resolved.embed` を `CommonEffectRecursiveSource.Typing` に渡す。外部計算は単相束縛であり、`External.scheme` と `raw` は別経路。 `Typing` / `BindingTyping` は相互帰納で定める。証明は環境の二つの解釈を `external_context_related` でつなぎ、`raw_models_exact142` と実際の solver 要素のモデル健全性を合成する。I-142 の外部即時行追加に対応し、外部値の中の閉じた潜在行には `TyTerm Empty` の制限が残る。 [C677 入口][c677] · [C677 証明][c677proof] · [独立規則][typing]

| 規則 | 仕様照合 |
| --- | --- |
| 変数・リテラル・λ・適用・let | `var` は外部計算を含む単相束縛か、保存した環境と値の再型付けを使う。適用の引数は computation。値 let と計算 let の経路を分け、後者は右辺の評価行を合流する。 [§10.2](../../../spec/10-inference-core.md#L23-L40) · [§10.5.1](../../../spec/10-inference-core.md#L148-L182) |
| 分岐・直積・射影・record・field・variant | 分岐は値型の和と行の和。射影は対象の行を保持する。record は型付きの先頭 field と残り、variant は payload の行を保持する。 [§10.5.1](../../../spec/10-inference-core.md#L168-L182) · [§4.3](../../../spec/04-types.md#L76-L119) |
| request・handler | `lookup`、handler の `permission.allows key = true`、局所型の全称、action からの残余と arm の合流が構成子の前提にある。継続は action の元の行を保持する。incoming permission は外部 computation の受け手への可視性注釈に由来し、`.all` は glob、`.only` は列挙。 [対応表][c677design] · [§10.5.2](../../../spec/10-inference-core.md#L184-L230) · [§10.11](../../../spec/10-inference-core.md#L377-L389) |
| protect・release | `Typing.boundary` が scope と mask 付きの transport を即時行へ適用する。境界契約から来る mask と scope が `embed` に残る。構成子別の仕様節は設計の対応表にある。source elaborator が annotation からこれらを作ることは信頼境界にある。 [対応表][c677design] · [§10.3.2–4](../../../spec/10-inference-core.md#L56-L114) · [§5.4–5.5](../../../spec/05-effects.md#L85-L143) |

C677 の固定 `c61e030e981d565905cc133acb53e8408073ab80` の命題・入口 blob は `49a91212e6918ea5838889d31d14e542cee80506`、専用監査は `e2cd7439ff2922aff5b5db19da2dec4a31f17297`。証明 `0f83dca0a3e413bb38845473f1913c4748dc99e7` から C687 の周報まで不変。独自対照は別のキー 89/97 と外部行 107/109 を使う。同じ構文の handler が正しいキーで成功し、別キーで拒否し、別キーを重複させると `wellKinded` 自体は真でも不正表となる。`.all` を `.only [97]` に替えると `coreView` が等しいまま拒否。protect に対応する release を足すと成功し、release の mask だけを変えると拒否。効果付き外部 let は代替を返し、同じ計算を純粋な受け手に渡すと拒否され、外部行だけを空にすると成功する。 [独自対照](Probes.lean#L15-L86) · [C677 周報][handoff677]

### C678 — 固定契約と実反例

`resume` は C677 の実 `infer` の `.deferred f` でだけ起動する。binder の自己比較を除き、既存の全称除去・正規化を適用する。保留のままなら `resumedDeferred_exact` で同じ宣言結果集合を特徴づける。固定命題は任意の許容入力と任意の宣言的結果について、実返却の具体化 `≤ out` を要求する。C680 周報の「同値まで」という説明より弱い契約だが、代替の不在は弱い方も否定する。C678 の専用設計は主型性を別途固定すると記す。記号的 family は ground-key の入力では表現できず、主型性の別 `Prop` も C678 にない。 [入口・残余][c678resume] · [命題][c678] · [固定設計][c678design] · [C680 周報][handoff680]

```yulang
act echo:
    our echo: 'a -> 'a
my mixed = catch echo::echo true:
    echo::echo x, k -> (x, k)
    v -> v
```

`MixedShape.least_declared` が `Bool ∪ (Any × (Never ! ∅ → Bool ! {echo}))` と空の即時行を導出し、`KernelReplay.frozen_empty` が実 `resume` の代替列の空性を `cbv` で証明する。したがって `frozen_candidate_refuted` は実行ガードや未仮定の成功から独立に成立する。凍結 `de67909c025270e977f45d012314597735a23b4f` の契約 blob `ac2b3836cf4190e5fc4fe61af602e4f5654aa330` と専用監査 `51d940672aee688d0062494654165f655952e1f1` は不変。固定以来の既存パスの差分は集約3件への追記と心拍だけで、反証とその依存を含む C678 既存ソースの置換はない。 [カーネル反証][kernel] · [C678 周報][handoff678]

### C687 — 検査が意味する範囲

`covered = FinalCheckedEntry.checked || VariantPathResume.check`。前者は `CycleEntry.checked || ProductDependentResume.check`、さらに `CheckedImage.covered || (PipelineImage.check || CompoundResume.check || ProductResume.check)` へ展開される。`PipelineImage.check` の五枝は mixed、top-dependent、repeated spine、literal call rejection、negative template。実装から結果への依存は以下のとおり。 [最終入口][final] · [集約][cycle] · [パイプライン][pipeline]

| 枝 | 実際に調べるもの |
| --- | --- |
| Direct receipt | `raw` を生成し、ゼロ全称除去、直接または `prepare` 後の正規化、全節の `clauseCheck`。型原子の lower/upper 文法と width-tail 条件を検査する。 |
| Deferred receipt | **実 `C677.infer i`** を呼び、`.deferred f` の場合だけ `reduceDeferred f` を正規化して全節の同じ文法を検査する。先行の `infer` は経路によって `solveClause` まで実行する。 |
| Mixed・top・spine・negative・compound・product・dependent・variant | `CertifiedCellResume.check` などを経て `UpperResume.check`。**実 `previous.base i`** が `.deferred f` のとき、ラティス露出と decoder で `f` を変換し、`EnvelopeResume.inspect` が正規化・局所スロット圧縮・全節の `CertifiedRigid.checked` を確認する。先行入口は `proceed` から実 solver を呼び得る。 |
| Literal call rejection | `LiteralCallReject.impossible i.body.embed`。型を持たない非関数適用を AST から検査する。この枝は実返却の非空性を必要としない。 |

`covered` の外部入力は宣言表・外部注釈・AST だけで、solver が実際に返す中間タグや残余にも依存する。候補の中身、勝者、解の証拠を渡す引数はない。終端の `.inferred` を見て真にする定義でもなく、正規化後の節の文法と拒否証明を渡って任意の宣言結果を回収する。例えば `echo` の関数位置を Int リテラルに替えると `covered = true` で結果は拒否。逆に、C676 の `{ x: true, y: 1 }.x` を純粋な Bool 受け手へ渡す対照と、C681 が回復した `FreeAxisFamily.input 31 0 1` は、最終入口から代替を得るが `covered = false`。従って検査は実返却の有無と同値ではない。検査を通った入力について全宣言結果を回収する定理として有効であり、独立した構文断片の全入力が検査を通る定理は別に要る。 [直接検査][direct] · [実保留の検査][deferred] · [節検査][clausecheck] · [段階検査][upper] · [保留の検査と実行][envelope] · [拒否][literal]

`final_exact` の左辺は C677 と同じ `Declarative`。右辺は **実際の** `(final i).alternatives` に属する `a` の行・値パラメータによる具体化と `out` の相互包含。順方向は各検査の readback を用い、先行入口が確定した結果を後段が保持することを利用する。逆方向は実返却の健全性と、独立判断の subsumption を用いる。型付けできる `VariantAudit.cross` は `covered = false`、返却代替なし、正確な残余が保持される。対応する値型は `top`、即時行は空。二つの局所がともに負の直積座標と正の variant にまたがる。引数 `((b, a), a)` に対する結果 `:tag (a, b)` の `b` を Bool にした対照では先行入口で回収できる。 [同値][final] · [実対照][variant] · [subsumption][subsumption] · [独自対照](Probes.lean)

`CycleEntry.principal_criterion` は `checked` が真の **CycleEntry.run** を対象にする。ある実返却候補が他の候補の全具体化を上から覆わせる条件を、`∃ a ∈ alternatives, ∀ out, Declarative i out ↔ Up a out` と同値にした。順方向は各実候補の健全性、逆方向は全結果の回収と subsumption を要する。候補の自己被覆だけでは他候補を覆えない。型を持たない検査済み入力では空列で両辺とも偽、一候補の検査済み正例では自己被覆から主型になる。一般の支配候補の存在や決定手続きは得られず、この同値の対象は最後の variant 追加より手前の入口である。 [定義と単一候補の補題][principal] · [CycleEntry の定理][criterion]

### 五つの決定例と C676 の対照

| §10.26.5 の例 | C687 の `covered` | 証拠 |
| --- | --- | --- |
| `echo` の `k x` | 真 | C677 は保留。C678 の deferred receipt で一代替。浅い継続の行に同じ操作が残る。 |
| `strip` / `strip2` | 真 / 真 | 純粋 Bool 条件、共通の外部計算を用いた二入力は direct receipt。任意の外部 action についてモデル同値を証明済み。effectful な条件はこの同値に含めない。 |
| 記号的 `send` | 入力に表せない | 固定 Int/Bool の二入力は真。一つの Nat key で両者を同時に表せば衝突し、異なる数を列挙しても同一の量化変数と行を結ぶ構文にならない。 |
| `both` の捕捉 let | 真 | 実生成の二節の文法検査をカーネルで確認し、任意の捕捉行の例を最終入口の実代替へ `final_exact` で接続。実返却リストの全列挙時間は測っていない。 |
| `one` | 真 | 空の即時行の最小結果を実候補で回収し、任意の即時行への弱化を証明。 |

§10.26.5 は C676 の五つの質問の例を再掲しており、上表は両方に対応する。ほかの C676 AST 対照は外部環境を C677 の `External` へ写し、元の操作キーを 89/97 に変えて検査した。衝突対照の `covered` は真でも、宣言キーの重複で `Admissible` が偽となり実返却は不正表。`covered` と入力表の適格性は、定理でそれぞれ検査する。 [C676 §1–5](../supervisor-audit-2026-12-07-c676/README.md#L45-L126) · [実行表](coverage.txt) · [捕捉 let の証明](Probes.lean)

既存 fixture にない独自の正例は、異なる側の射影を持つ閉じた分岐。右辺の二つの組と射影をそのまま AST にし、`covered = true` をカーネルで確認する。 [独自対照](Probes.lean)

```yulang
my choose_projection = if true: (1, true).0 else: ((), 2).1
```

## 指摘と反例

1. **固定完全性の反証。** 上の `mixed` は許容入力で宣言的に型付けでき、C678 の再開後に実代替がゼロ。後続入口での回復は凍結済みの定理候補の反証を変えない。 [カーネル反証][kernel]
2. **最終入口の範囲。** `VariantAudit.hidden` の負の直積中にある tagged payload は解ける。`cross` ではもう一つの局所を負の座標と正の結果 variant で共有する。変異後も `Declarative … (top, ∅)` を導出できるが、検査は偽で実代替がない。これは未対応の相関であり、言語上の型エラーを示さない。 [カーネルの型付けと実行対照][variant] · [独自対照](Probes.lean)
3. **主型の存在は別義務。** `echo` の `k` を Int リテラルに替えた `1 x` では検査が真で代替ゼロ。従って主型の存在を述べるには少なくとも型付け可能性が要る。型付け可能な複数候補では、例えば抽象的に純粋な Bool と Unit の二つの単点候補の上方閉包を和で取れても、一方が他方を覆うことはない。これは候補間の条件の必要性を説明する例であり、C687 の実入力で主型が存在しないという反例ではない。 [拒否][literal] · [主型の量化][principal]
4. **記号的な family の欠落。** §10.26.5 の `send` は、`cell 'a` の操作キーと継続の値型の両方に同じ全称変数が必要。 `cell int` と `cell bool` を同じ `Nat` に落とすと `Nodup` に反し、別々の `Nat` に落とすと二つの実例が得られるだけ。必要な相関は宣言型から値・行に伝播する記号的な構造で表す。 [§10.3.1](../../../spec/10-inference-core.md#L44-L54) · [決定3](../../../spec/10-inference-core.md#L951-L961) · [C687 の固定 family 対照](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143FixedSend687.lean#L111-L140)
5. **重複フィールドの拒否が保留に戻る。** 純粋な `Bool -> Bool` の受け手 `gate` に `gate({ x: 1, x: true }.x)` を渡す。先頭の `x` は Int で、C677 は拒否する。C687 は `covered = false` で最終結果が `.deferred`。現状では拒否まで辿り着けないという実行上の差であり、条件付き同値の適用範囲外。純粋な Bool の先頭フィールドと別ラベルを使った C676 の正例は、C687 の検査が偽でも代替を返す。 [first-field-wins の仕様](../../../spec/04-types.md#L76-L119) · [実行表](coverage.txt) · [再演](DuplicateField.lean)

## 表現上の境界

### C685 — 最小 handler 型と閉型項

`HandlerExact.least_exact` は一つの実 handler と任意の出力を量化し、宣言的結果全体が特定の意味的 computation の上方閉包であることを証明する。 `no_closed_handler_term` は任意の `TyTerm Empty` の `eval` がこの値型と相互部分型にならないことを示す。`RowTerm Empty` は空と join しか持たず、深さ4・観測ランク2で継続引数の内側の行まで区別できる。外側の潜在 effect を別欄に逃がしてもこの反例は残る。 `no_closed_argument_readback` にも具体化された引数が閉行しか持たないという条件がある。意味的な最小型は存在し、現行 scheme 全般の不可能性はこの定理から出ない。 [最小型](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143HandlerExact685.lean#L12-L59) · [閉型項の否定][pole] · [RowTerm](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/CorePresenceGenerationModel.lean#L38-L58)

証明では一つの操作 `ask` を `'a` で呼び、応答 `((('a → 'a) → 'a) → ('a ∪ ('a → 'b)))` を持つ計算を使う。action の let で応答値を捨てて unit を返す。操作 arm は継続をそのまま返し、通常 arm は unit を返す関数を返す。応答の一般 union は source の操作署名に注釈できない。次は通常の表面構文で、同じく一つの操作と二つの arm により継続の潜在行を観察する最小形。C685 の深い引数障害は上記の Lean 応答型で証明されている。 [実 AST](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143NestedActual682.lean#L17-L30) · [注釈の制限](../../../spec/04-types.md#L309-L313)

```yulang
act ping:
    our tick: () -> ()
my saved = catch ping::tick():
    ping::tick(), k -> k
    v -> \u -> ()
```

§5.1 は戻り側の潜在行を既定とし、§5.5c は行を省略した引数の全能性を定める。旧設計の行上界は head と tail と重みを扱う。したがって、まず内部の閉表現を仕様の行に合わせる課題がある。閉型項の現状から仕様の型を狭める根拠は出ない。 [§5.1](../../../spec/05-effects.md#L19-L37) · [§5.5c](../../../spec/05-effects.md#L156-L163) · [素材の所在](../../../spec/00-sources.md#L18-L30) · [旧行上界](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L149-L171)

### C686 — 二行の非交差と行節への射影

`PackedRowFixture.atoms` は実行形式の型原子一つ。左は `never ! ∅ → any ! ∅`、右は入力行だけが `A`・`B` の二矢印の和である。C686 周報は Unit-to-Bool と呼ぶが、封印された式の端点は bottom-to-top。`retained_type_atom` と `graph_exact` により、型原子を残した比較はちょうど `∀ p, ¬ (A p ∧ B p)` を表す。非交差な `({ping}, ∅)` と `(∅, {ping})` の成分別の和は非交差でなく、一節では表せない。 `no_finite_cover` は無限個の相互に交差する witness pair を使い、有限個の union-closed 節での被覆も否定する。`FreshKeyCopy.no_arbitrary_cover` は有限記述の既存 scheme に限定し、記述にないキーのコピーを利用して任意の添字集合に強める。別の `RowBoundaryActual.exact_parameter_family` は C685 handler の一行の全能上界を扱う定理である。 [型原子](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143RowBoundaryActual686.lean#L12-L49) · [実行形式と gate](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143PackedRowFixture686.lean#L11-L63) · [有限被覆][rows] · [fresh key](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143FreshKeyCopy686.lean#L99-L139) · [一 head の反例](Probes.lean)

表面で二本の矢印の和を生む短い例。両方の引数行を具体化して固定する。 `with_pure` の分岐を加えても `either` の値型が広がらないという比較が、Lean の原子に対応する。実 fixture は手で組んだ packed 原子なので、この source から同じ原子が生成されたという検証はない。

```yulang
my pure(x: never []): [] any = ()
my either(c, f: never ['a] -> [] any, g: never ['b] -> [] any) =
    if c: f else: g
my with_pure(d, c, f: never ['a] -> [] any, g: never ['b] -> [] any) =
    if d: pure else: either(c, f, g)
```

現行仕様は head・和・包含・衛生的な残余を使い、§10.24 はいまの行 scheme の対象を限定している。旧 subtraction 設計の `mask` は一つの行の既知の表層を対象とする。二行の非交差とは別の条件である。引いた残余のモデル保存、行による型比較自体、fold した表示の規則は確定済み。未決なのは、内部の混合原子を越えて非交差を利用者が書ける公開制約にするかである。 [§10.1–2](../../../spec/10-inference-core.md#L9-L40) · [§10.24](../../../spec/10-inference-core.md#L844-L854) · [素材の所在](../../../spec/00-sources.md#L18-L30) · [旧 handler 減算](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/handler-row-subtraction.md#L675-L704)

### C683/C686 — record の必須観測と任意観測

```yulang
my choose(c) = if c: { x: true } else: {}
my fill(r) = { ..r, x: false }
```

一ラベルの `choose` が C683 の最小の和の形。 `union_no_flat` は required Bool と exact-empty の和を比較し、`x` の必須観測は偽、任意 Bool 観測は真、任意 Unit 観測は偽となることから、必須 field 表＋一つの開閉フラグでの表現を否定する。 `inter_no_flat` は同じ二項の交差で、必須 Bool の条件が残っていても任意観測が別に動くことを示す。C686 の `OpenMeetBarrier.tied_impossible` は開いた二項に拡張し、必須 Bool と任意 Unit の比較を一つの payload 表に結びつけると破れる。 `SplitDefault.split_changes_required_read` は `fill` のような default により、その別の任意セルが必須読みの結果を変えることを示す。独立した二表はこの表現の修復の一つで、和・交差を残す表現も候補になる。C686 の optional/absent の縮約には fallback に関する明記された条件がある。 [C683 の一ラベル反証][record] · [C686 の tied profile 反証](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143OpenMeetBarrier686.lean#L14-L56) · [default 観測](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143SplitDefault686.lean#L47-L81) · [optional の条件](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143SplitOptional686.lean#L62-L66)

§4.3 は required/optional の違い、first-field-wins、意味的合同性、未知 spread の optional 制約と結果の union を既に定めている。旧言語レポートも required と optional を分け、optional の観測を required の証拠にできないとする。 §10.25–27 の旧 tail 境界は証明のモデルを選ぶ際の注意である。内部の二表化に owner の新しい言語判断は要らない。 [§4.3](../../../spec/04-types.md#L76-L119) · [§10.25](../../../spec/10-inference-core.md#L856-L872) · [§10.27](../../../spec/10-inference-core.md#L981-L989) · [素材の所在](../../../spec/00-sources.md#L3-L16) · [旧レポートの record](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/yulang-language-report.md#L685-L695) · [旧レポートの部分型](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/yulang-language-report.md#L763-L775)

## 軌跡と範囲

件数は C679〜C687 の新設モジュールについて、入力 `Input s` を取る具体的な `Outcome s` の入口を数えた。 `entry.base` の略記、同じ stage 内の再試行・下請け、decoder を引数に取る汎用 adapter は重複算入しない。認識器は**具体的入口に新しく接続された形状検査の段数**。一つの段の内部で複数の構成子・向き・補助関数を調べても一段。既存の正規化と節の検査を再利用するだけの段と、入口を選ぶだけの集約入口を除いた。

| 周 | 入口 | 認識器 | 新しい処理の代表例 |
| --- | ---: | ---: | --- |
| C679 | 5 | 3 | MultiRigid、未使用 let、純粋 pair の展開。Combined と GuardedFinish を入口に含めた。 |
| C680 | 5 | 4 | Symbolic、Axis、リテラル矛盾、Repeated。RecheckReject は旧拒否の再検査。 |
| C681 | 2 | 2 | Envelope、FullyShared。深い矢印と共有 binder。 |
| C682 | 2 | 2 | Nested、Default。結果観測と default。 |
| C683 | 10 | 10 | Closed、Spine、Layered、Width、Aligned、Layout、Lattice、Compatible、Endpoint、Repair。 |
| C684 | 9 | 9 | Split、Optional、Universal、Upper、Dual、Lazy、Mixed、Open、Directional。 |
| C685 | 5 | 5 | Meet、Strong、UsedFallback、Self、Structured。 |
| C686 | 6 | 6 | Required、RecursiveRecord、Join、SplitOpen、SplitOptional、DeepSplit。 |
| C687 | 13 | 9 | Mixed、Top、Spine、LiteralCallReject、Negative、Compound、Product、ProductDependent、Variant。PipelineImage、CycleEntry、FinalCheckedEntry、Variant の final が集約。 |
| 計 | **57** | **50** | 凍結された C678 の入口は集計外。 |

進展の一部は合成に使える。有限の型サンプリングの反証から観測に応じた fresh tag と向き付きの比較に移り、記号行の射影限界、record の表現限界、独立判断の subsumption を得た。一方、外側の実行は多数の形状検査を直列に走り、先行する保留だけを後段で読む。 `cross` が示すように構成子を一つ組み合わせても全体の検査に閉じている保証がない。周報は全入力の完全性を宣言せず、C687 の各主型性結果も例または条件付きの範囲を述べている。C680 周報の「同値まで」という量化の記述だけは固定契約と食い違う。 [C679 周報](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/handoff/dots-cycle-679.md) · [C680 周報][handoff680] · [C686 周報](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/handoff/dots-cycle-686.md) · [C687 周報][report]

C677 の固定から C687 の周報まで、既存ファイルの変更は `lean/Yulang.lean`、`lean/Audit.lean`、`lean/README.md` の末尾追記と `notes/heartbeat/dots-main.md`。新規は Lean と設計・検証・周報。Rust、parser、`syntax-reference/`、`spec/`、`notes/plan/`、Lake 設定の差分はゼロ。 [常設指示](../../plan/dots-standing-orders.md#L68-L76)

## 再現

統合を detached checkout した監査 clone と、C687 封印を detached checkout した Lean worktree を用いた。取得は `timeout 60 git fetch` で成功した。周報は封印直後の Git blob を読んだ。全 Lean package、全 `Audit.lean`、Rust と source elaboration は未検証。Yulang の例と Lean の対応は AST の対照で、実機の Yulang2 と比較していない。

```bash
bash notes/design/supervisor-audit-2026-12-08-c687/replay.sh \
  /home/momota1029/yulang-c687-audit-2026-12-08-dots
```

Lean 4.35.0 (`eb6cafb`)。依存の focused Lake build は `LEAN_NUM_THREADS=1`、`--wfail`、package の `--trust=0` で547 jobs。C677 の凍結と証明・C678 の固定ソース・C687 の44モジュールは明示的に `-j 1 --trust=0 -DwarningAsError=true` で再検査した。C687 の92 manifest 項目と別記の focused root の blob を照合。C677 の7＋6公理照会は保存出力と一致。C678 は `frozen_empty` と `frozen_candidate_refuted` を含む5照会。C687 は21個別監査、50実行ガード、241個別照会に加え、focused の6ガード・11再照会まで保存出力と一致。主要定理の公理は `propext`、`Classical.choice`、`Quot.sound` の部分集合。独自対照の既定セットは厳格設定の `--run` で終了コード0、11件の公理照会も許容範囲内。対照の実行ガードとカーネルの定理は区別して記録した。 [再演スクリプト](replay.sh) · [C687 公開記録](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/design/i143-c687-focused-verification.txt)

重複フィールド変異だけは通常の `--run` が長引いた。段階別診断では C677 が拒否し、C687 の direct receipt、deferred receipt、literal-call 検査はすべて偽。C680 の `AxisResume.prepare` を構成する八つの変換では、いずれも正規化後の節数が1だった。最終判定は、封印した Lean ソースと同じ定義をリンクした実行ファイルで `covered = false`、`outcome = deferred` を観測した。この一件は厳格フラグでコンパイルした実行対照として扱う。直接の `cbv` 試行では制限時間内に証明を得ていない。 [実行表](coverage.txt) · [独自対照](DuplicateField.lean) · [C680 再検査](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143RecheckReject680.lean#L22-L39)

```bash
bash notes/design/supervisor-audit-2026-12-08-c687/replay.sh \
  /home/momota1029/yulang-c687-audit-2026-12-08-dots duplicate
```


[c677]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I142ResolvedCore677.lean#L15-L88
[c677proof]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I142ResolvedCoreSound677.lean
[c677design]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/design/i142-c677-soundness-freeze.md#L10-L22
[typing]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/CommonEffectRecursiveSource.lean
[c678]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143ResolvedCoreResume678.lean#L186-L200
[c678resume]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143ResolvedCoreResume678.lean#L95-L147
[c678design]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/design/i143-c678-resume-freeze.md
[kernel]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Audit/I143C678KernelReplay.lean#L48-L61
[final]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143VariantDecoder687.lean#L119-L151
[cycle]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143CycleEntry687.lean#L14-L45
[criterion]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143CycleEntry687.lean#L67-L82
[pipeline]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143PipelineImage687.lean#L14-L67
[direct]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143DirectReceipt687.lean#L13-L22
[deferred]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143DeferredReceipt687.lean#L17-L38
[clausecheck]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143DirectRecovery678.lean#L17-L23
[upper]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143UpperResume684.lean#L19-L40
[envelope]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143EnvelopeResume681.lean#L22-L50
[literal]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143LiteralCallReject687.lean#L110-L118
[variant]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Audit/I143C687VariantPath.lean#L10-L53
[subsumption]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143Subsumption687.lean
[principal]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143ScopedPrincipality687.lean#L14-L57
[report]: https://github.com/momota1029/yulang/blob/021801b14c3382fb2e396181a13f4c65eb755655/notes/handoff/dots-cycle-687.md
[handoff677]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/handoff/dots-cycle-677.md
[handoff678]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/handoff/dots-cycle-678.md
[handoff680]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/notes/handoff/dots-cycle-680.md
[pole]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143HandlerPoleBarrier685.lean#L29-L69
[rows]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143DisjointRows686.lean#L70-L130
[record]: https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143ClosedOverlapBarrier683.lean#L14-L82


## 方向の提案

**監督への推奨は A。** C687 の exactness を実績として受理し、次の指示では入口を一つ選び、先に対象断片とその境界を固定する。C678 の反証は基準として残す。各段の計算と検査証明書を一緒に返す入口にすれば、外側で同じ残余を何度も求める必要がなくなる。最初の拡張は、owner の決定3が求める記号的 family を小さな断片で一度貫通させる。 `send` の同じ中心を署名・値・行の三箇所で共有し、捕捉された中心も局所中心と区別する。

| 選択 | 費用と得られる定理 | 必要な owner 判断 |
| --- | --- | --- |
| **A. 判定可能な断片を閉じる** | 中。構文または正規化前に定めた制約クラス `Fragment i` を明記し、`Admissible i ∧ Fragment i → covered i = true` を構造・制約の規則から証明する。まず現状の `covered i → exact` を受理する。次に `Admissible i ∧ covered i = true ∧ (∃ out, Declarative i out) → Principal i (final i)` を目標とし、実返却済みの一 scheme の上方閉包が全宣言結果に一致すると示す。候補の支配を証明できない場合はその最小例を残す。断片外の保留は決定1に従い明示し、モデルを保存して先へ渡す。断片は一般化・極性・型構造を合成する規則で広げる。 | 限定した監督上のマイルストーンに新規の言語判断はない。記号的 family、let の捕捉、subsumption の方針は決定済み。 |
| **B. 型・行の内部表現を拡張する** | 大。構造化された family のキー、閉型の潜在行、独立な record presence、混合原子や occurrence selector を持つ IR を設計し、生成・残余・比較・射影・readback を再接続する。最初の定理は既存判断への保守性と新しい制約の全モデルの回復。任意入力での完全性はその後の定理。指定された有限の `m` キーでも旧方式にはちょうど `2^m` scheme が要る。 [有限キーの最適数](https://github.com/momota1029/yulang/blob/f954678df619679f2d4a7b197b9d86f4f5fd0aa9/lean/Yulang/I143FiniteRowSchemes686.lean#L99-L110) | 内部表現に留めれば既定の意味を維持できる。利用者が非交差を注釈して要求できる言語へ広げる場合は下の判断が要る。 |
| **C. 検査済みの制約付き scheme を回復する** | 中〜大。A の後に、行へ射影できない型原子を、同じ binder と制約を持つ有資格 scheme として扱う。全モデル・代入・subsumption を証明し、充足や全称の検査を通った scheme だけを実返却に入れる。C686 の原子はこの表現なら失われない。完全性を得るには全対象で検査が終わること、および解が実返却または型なしの証明に到達することが別途必要。 | exact な内部残余の保存は決定済み。公開 API で相関する条件を利用者に読ませる場合だけ下の判断が要る。 |

### 未決の owner 判断 — 二行の非交差をどこまで公開するか

[二行の例](#c686--二行の非交差と行節への射影)の `with_pure` では、一方だけに `ping` があると同じ出力型に収まり、両方に同じ `ping` があると比較が変わる。普通の effect 和そのものに排他を加える必要はない。

- **延期。** 混合原子を内部に保持し、通常の型・行に安全に復元できる箇所だけ従来の表示を使う。公開できない相関は明示した残余として境界まで運ぶ。これを推奨する。
- **公開表示。** チェック済み scheme の条件として、二行が同じ符号付き出現を共有しないことを表示する。必要になれば書ける注釈としても設計する。公開する場合、境界を越える表示上の identity と signed occurrence の対応を別途決め、代入時に条件を再検査する規則を明示する。

required/optional の意味、shallow 継続の潜在行、family 変数の一般化は仕様に答えがあるため、この判断に含めない。 [記号行のモデル](../../../spec/10-inference-core.md#L844-L854) · [決定1–5](../../../spec/10-inference-core.md#L921-L979) · [record の仕様](../../../spec/04-types.md#L76-L119)
