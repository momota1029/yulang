# C676 独立監査 — 名前解決済み小核の推論健全性

監査日 2026-12-07。監督指示は統合コミット `03a3ae5322bf2b41606a483bc93175f76b8ad680` の I-141。固定は `8a359670a543066cfdd527d3f86e7e1ba8a49584`、証明と専用監査は `18e312cf04f1ab38565ab0c7dcaf62ac9258ab03`、C676 周報は `c03ad78a4cd1846487674249cc375fd12ffd9640` から読んだ。2026-12-06 の AST 入力、12-07 の名前解決済み AST と elaborator を信頼する決定を適用した。 [I-141](../../plan/dots-inbox.md#L1773-L1783) · [常設指示](../../plan/dots-standing-orders.md#L68-L76) · [C675 周報][handoff675] · [C676 周報][handoff676]

**判定。固定された Lean 命題の健全性は成立する。I-141 の仕様との対応は Partial。** 短い証明は、既存の構文帰納による生成の正確性と、既存の求解部品の全具体化健全性を接続している。操作キーの一意な対応、permission と境界の来歴、閉じた型構文で表せる署名の範囲は、この定理を source の判断として使う際に明示すべき条件となる。

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. 固定 | Pass | C675 の命題と推論入口の blob は `9a689cdff38b6f01b860b79206b9bf8a769199a5`、専用監査は `7cbeae7553fa2cdffe22093b5de8cf892e09ca26`。固定から証明まで同一。C674 固定からの既存 Lean パスの差分は集約三ファイルへの末尾追記だけで、C672–C674 の固定・監査パスにも差分がない。 |
| 2. 入力・前提 | Partial | 入力は `Resolved`、`List (CompTerm Empty)`、`Declarations Empty`。候補・成功証明・生成制約・求解済み割当ては入力にない。実返却の非空も確認した。二つの操作宣言を同じ行キーに割り当てても `wellKinded` が通るため、宣言同一性の表現は信頼側の契約に依存する。 [入力と命題][frozen] · [キー衝突の対照](Probes.lean#L84-L105) |
| 3. 独立な宣言的判断 | Pass | `Typing` と `BindingTyping` は AST の構成子と値・行の意味論による相互帰納。生成器・充足・求解を判断の定義から参照しない。 [判断の構成子][rules] · [既存 exactness][exact] |
| 4. 仕様との対応 | Partial | let、application、減算、再送出、符号付き境界、データ構成子、包含の向きは対象断片の規則と対応する。操作 identity、permission、表せる閉じた外部環境、および規則ごとの仕様節の対応に下記の限界がある。 |
| 5. 実行例と定理適用 | Pass | 独自の正例で実返却リストが非空、負例で `.rejected`。unit では実リストの要素と全具体化の型付けを kernel で確認した。多相 handler の保留とキー衝突も再現した。 [Lean 対照](Probes.lean) |
| 6. 厳格ビルド・公理 | Pass | Lean 4.35.0、focused build 214 jobs。凍結・証明モジュールを厳格オプションで直接検査。C675 と C676 の専用監査出力は保存出力と一致。主定理の依存公理は `propext`、`Classical.choice`、`Quot.sound`。 [監査出力][strict676] |
| 7. 範囲 | Pass | 量化するのは返却済み代替の全具体化。C676 周報も全入力の解の回収、主型性、停止性を別義務としている。 [固定命題][claim] · [C676 周報][handoff676] |

## 命題と依存の追跡

任意の scope 数と入力 `i` について、任意の `a ∈ (infer i).alternatives` と、`a` の任意の行・値パラメータ `r, v` を取る。結論は `Declarative i (a.instantiate r v)` である。各行パラメータは `Nat × List Int → Prop` 型の行で、有限台の制約はない。行と値は同じ scheme の同じ行割当てで読み戻す。任意の型付けから出力の存在を導く含意や、保留 formula の充足を前件とする含意はこの命題に含まれない。 [命題・具体化][claim] · [行の意味論][common]

- `Declarative` は `Resolved.embed` で構成子を写し、`Typing` を適用する。`declaredContext` は型構文の `eval` を `.mono` に入れ、`interpretAll` は各署名の有限構文を評価する。意味的な署名関数を呼出側が渡す欄はない。`Binding.signature` は共有モジュールにあるが、C675 の外部環境や到達する構成子はこれを作らない。`Typing.var` はリストを引き、`BindingTyping.poly` は保存した式と字句環境を求められた値型で再び純粋に型付けする。`letValue` は未使用の右辺にも純粋な導出を要求する。 [C675 の解釈][frozen] · [宣言解釈][interpret] · [判断の構成子][rules]
- `Comp.le` は値と行の比較の積。`Common.Subtype` は全観測深さで要求を保存する `CommonFinite.ProducerLe`。record/variant/arrow は `CommonSyntax` の構成子から意味を与え、行の和と包含は述語の選言と含意。境界は指定 scope と mask で重みを移し、残余は同じキーかつ全重みゼロの出現を除く。これらの定義に制約式や solver の返却値は現れない。 [computation 比較][comp] · [Common の型・行と矢印][common] · [境界 transport][transport] · [残余][residual]
- `raw_models_exact` は閉じた宣言と環境から `ContextRel` を内部で組み立て、`generate_recursive_effect_exact` へ渡す。既存定理は `generate_recursive_single_exact` を使い、式の構造帰納で生成側を各 `Typing.*_iff` に接続する。結果スロットには `none` に置いた同じ `result` を使う。この両方向は二つの定義を結ぶ補題である。 [C676 証明][proof] · [帰納の入口][exact] · [公開される同値][exactEnd]
- `erase_zero_universals_exact` は `Fin 0` の唯一の割当てで意味を保つ。`solve_clause_members_model` は flat 先行検査を通った実返却を取り出し、`all_parameters_models` → `compile_reflects` → `pack_exact` で元の clause に戻す。`infer_members_model` は直接正規化・前処理後の正規化をともに扱い、`normalise_exact` と必要な場合の `prepare_exact` で元の式に戻す。flat 検査が解を取り逃さない補題はこの証明で使わない。 [C676 証明][proof] · [pack と求解の接続][packed] · [前処理][prepare]

## 規則の仕様照合

I-141 §3 は各宣言的規則への仕様節の添付も求めている。凍結モジュールの `Declarative` の docstring と固定設計に節のまとめがあり、再利用した `Typing` の構成子ごとの出典は付いていない。以下は監査で照合した対応である。 [I-141 §3](../../plan/dots-inbox.md#L1779) · [固定設計][design675] · [判断の構成子][rules]

| 規則 | 照合と対照 |
| --- | --- |
| 変数、literal、λ、let | λ は本体の潜在行を持つ純粋な値。構文値かつ純粋なら `letValue` が使え、外側の環境を共有して各参照で右辺を型付けする。`letComputed` は一つの値型を共有し、右辺と本体の行を合流する。恒等関数の二型使用は成功し、同じ関数を返す application を右辺に置くと二型使用は拒否。未使用の operation 右辺も純粋な受け手では拒否。 [§4.7](../../../spec/04-types.md#L251-L284) · [§10.5.1](../../../spec/10-inference-core.md#L160-L175) |
| application と部分型 | 受け手は `A ! ρa → B ! ρb`、引数は `A ! ρa`。結果行は関数式の行と `ρb` の和。入力行を無条件に足さない computation application である。矢印の引数と入力行は反変、結果と出力行は共変。通常の関数を効果付き引数用へ適応する source の cast は別の規則で、例として §5.5c の `int -> int` を `int [ping] -> [ping] int` へ渡す形に対応する cast constructor は C675 にない。 [§10.2](../../../spec/10-inference-core.md#L23-L40) · [§10.5.1](../../../spec/10-inference-core.md#L168-L180) · [§5.5c](../../../spec/05-effects.md#L156-L163) · [矢印の比較][commonArrow] |
| request・shallow handler | payload 行、操作自身、追加 head の和。局所型は request で選択、handler arm で全称。継続は元の action 行を保持し、作用するのは action の残余だけ。別キー、同じ操作の arm 内再送出、継続呼出しの各対照で、純粋な受け手は拒否。キーの一致を誤って与えた場合の反例は下記。 [§5.1–5.3](../../../spec/05-effects.md#L8-L83) · [§10.5.2](../../../spec/10-inference-core.md#L184-L230) |
| protect/release と許可 | 作用は即時行のみ。同じ座標・mask の相殺を許し、負の重みも capture を妨げる。保護だけを付けた action は純粋な受け手で拒否、対応する解除を足すと成功。不許可 arm は拒否。既定の高階の衛生性には fresh 座標や潜在 callback の transport の source 接続が別途必要。 [§5.4–5.5](../../../spec/05-effects.md#L85-L143) · [§10.3.2–4](../../../spec/10-inference-core.md#L56-L114) · [§10.11](../../../spec/10-inference-core.md#L377-L389) |
| 分岐、pair、record、field、variant | 分岐は両腕の union と行の和、pair は積と行の和。空 record の値は `exactEmpty`、拡張の tail は幅要求 `emptyRecord` 以下。field は単一 field の要求に対して receiver を比較する。同じ label の先頭が `int` で後ろが `bool` でも `bool` の要求は拒否し、同名 tag の variant への field も拒否する。variant 注入は payload の行を保つ。 [§4.3](../../../spec/04-types.md#L76-L119) · [§4.7b](../../../spec/04-types.md#L286-L307) · [§10.5.1](../../../spec/10-inference-core.md#L168-L182) |

## 指摘と反例

1. **操作の宣言位置と効果キーの対応。** `request` と `handler` は宣言のリスト位置を引くが、減算は `signature.key` だけで行う。別の操作 `ping` と `pong` にキー 19 と 23 を割り当てると、`catch ping(): pong(), _ -> true` を純粋な計算として消費する対照は拒否される。`pong` のキーだけを 19 に替えると `wellKinded` が成功し、同じ AST から代替が返る。仕様の同一性を保つ resolver ならこの入力を作らない。Lean の定理はこの入力も凍結判断に対して正しく扱うため、I-141 の仕様適合には、異なる操作 identity や family の型引数を同じキーへ潰さないという信頼側の契約が必要となる。 [§10.3.1](../../../spec/10-inference-core.md#L44-L54) · [§10.11](../../../spec/10-inference-core.md#L377-L389) · [kind 検査][declaration] · [対照](Probes.lean#L84-L105)
2. **permission と境界の来歴。** 同じ action・arms の許可を `.all` から `.only [23]` に替えると、効果 19 の arm が拒否される。両方の `coreView` は Lean 上で同一である。したがって `Core.Expr` だけを渡したとの説明では結果を再現できず、`embed` に残る注釈・incoming mask の対応が必要となる。また重み `−1` の位置に同じ座標の protect を置けば 0 に戻るため、任意の `Boundary` に fresh な由来を推定できない。ここは source と elaborated AST の接続範囲であり、任意の符号付き transport の規則自体は仕様どおり。 [§10.3.4](../../../spec/10-inference-core.md#L89-L114) · [§10.30](../../../spec/10-inference-core.md#L1173-L1194) · [AST 対照](Probes.lean#L84-L96)
3. **閉じた computation 環境の表現範囲。** `RowTerm Empty` が表す即時行は常に空である。Lean 対照が任意の `CompTerm Empty` についてこれを証明する。例えば §10.5.1 の外部 `action : int ! [io]` をそのまま一つの context スロットに置く前提は表せない。外部の既製多相 scheme も `declaredContext` で単相に限定される。操作署名では `extra` が呼出しの追加 head を記述するが、入出力型の矢印にある閉じた潜在行を一般に記述する欄ではない。閉構文の局所核としては整合し、任意の意味的な閉環境・operation 署名までの主張にはこの制限が効く。 [§10.5.1 の effect 付き環境例](../../../spec/10-inference-core.md#L160-L166) · [§5.1](../../../spec/05-effects.md#L19-L35) · [RowTerm][comp] · [対照](Probes.lean#L158-L173)
4. **実返却だけを量化することの限界。** `echo : 'a -> 'a` を持つ一つの操作で `catch echo::echo true:` の腕を `echo::echo x, k -> k x`、通常腕を `v -> v` にすると `.deferred`。独立判断では `bool ! {echo}` を直接導出できる。各局所型で payload と継続入力が一致し、継続の行は元の action の行である。保留は実行ガードで確認し、導出と、保留から実返却リストが空であることは kernel で確認した。したがって今の入口について「型付け可能なら返却する」はこの一例で成り立たない。比較として腕を `x` にすると代替が返る。外側から見えない局所型を上界に吸収できる規則であり、返却される外側の型に局所変数が現れたという反例ではない。source での escape 診断との対応は別途照合を要する。 [§5.1](../../../spec/05-effects.md#L19-L20) · [§10.5.2](../../../spec/10-inference-core.md#L196-L222) · [多相 handler の対照と導出](Probes.lean#L107-L156)

## 次の命題を左右する未決の solver 方針

以下のコードは source での問いを表すための例で、実行の対照は Lean AST に置いた。既定の値制限、捕捉した行の共有、作用位置での行変換、family 型引数の不変性、残余を落とさないこと、公開表示の要求同値性を前提とする。古い文書は指定 revision の素材として照合した。 [素材の優先順位](../../../spec/00-sources.md#L1-L6) · [旧設計の所在](../../../spec/00-sources.md#L18-L32) · [参照 revision](../../../spec/10-inference-core.md#L9-L19)

### 1. どの残余を入口で解き切り、いつ保留を返すか

```yulang
act echo:
    our echo: 'a -> 'a
catch echo::echo true:
    echo::echo x, k -> k x
    v -> v
```

- A. `∀ α, ∃ slots` の下の共有を含む消去まで入口で行う。この例にも実返却が必要で、完全性の結論を `Typing i t → ∃ a ∈ infer(i).alternatives, …` と置ける範囲が広がる。
- B. 最初の閉じない残余を `.deferred` で返して境界と残余の意味を明示し、別段階で再開する。入口単独の命題は実返却か残余モデルのどちらかへの対応となり、呼出側が受け取るスキームだけについての完全性は再開後に述べる。未検査の義務を返却済み `Alternative` に載せない。

§10.5.2 は剛直な局所型と量化順を決め、§10.1 は残余を黙って捨てることを禁じる。B3 の設計は認証済み返却に残余充足条件を移さず、遅延するのは伝播の計算と定める。旧案の hidden `HandlerMatchEdge` はそのまま採用できない。今回の全称残余をどの API 段階で解き切るかは決まっていない。推奨は当面残余を明示する B とし、完全性の対象とする再開入口を先に特定すること。 [§10.1](../../../spec/10-inference-core.md#L9-L19) · [§10.5.2](../../../spec/10-inference-core.md#L210-L220) · [B3 の確定方針](../2026-11-07-common-inference-refinement.md#L255-L272) · [旧 handler 設計][oldGen]

### 2. 残余をどこまで標準化するか

```yulang
my strip(action: [flip] _) = catch action:
    flip::coin(), _ -> true
    v -> v

my strip2(c, action: [flip] _) = catch (if c: action else: action):
    flip::coin(), _ -> true
    v -> v
```

同じ action 行を二度合流しても `ρ ∪ ρ = ρ`。条件が純粋な `bool` の具体化に絞ると、どちらも同じ捕捉・残余の作用を表す。一方、後者の生成には分岐から増えた存在スロットと包含がある。

- A. 存在スロットと signed `RowExpr` を保持する exact な残余表現を許す。主型の関係を出力のモデル集合の同値で述べれば、異なる残余グラフを許容できる。
- B. 上界・下界を投影し、scope の改名と join の冪等性まで折り畳んだ残余を要求する。同じ観測可能な行関係について同じ残余を返す、という主型結果の一意性が追加の義務になる。

公開表示の標準形と、旧実装の directed replay の正規化は定まっている。表示の規則から `Outcome.residual` の存在スロット・変換・選言を含む内部正規形は決まらない。§10.22 と §10.24 はそれぞれ普通の DNF・行スキームの範囲を記している。推奨は先に A の意味保存を固定し、B の同一性は API が必要とする観測で指定すること。 [§7.4b](../../../spec/07-display.md#L117-L131) · [§10.22–24](../../../spec/10-inference-core.md#L824-L854) · [旧 replay][oldReplay] · [旧表示設計][oldDisplay]

### 3. 未確定な family 引数の区間を、どの入口と出力で扱うか

```yulang
act cell 'a:
    our get: () -> 'a
my send(x) = catch cell::get():
    cell::get(), k -> k x
    v -> v
```

継続への `x` から family の実引数に下界が付き、継続の元の行にも同じ family 引数が現れる。例えば `x : int` から生じる `int ≤ α` だけでは、`cell int` と `cell any` を同じキーにできない。

- A. 完全性を C675 の閉じたインスタンス済みキーの入力に限定する。上の例の各 ground インスタンスを個別に扱う命題になる。
- B. 宣言の identity は固定し、実引数の中心と区間は solver 側の共有スロットとして追加する。未確定のままの `send` に対し、同じ中心を持つ入出力と行を同時に具体化する主型が必要になる。外部と共有しない中心だけを消去するなら、その存在投影の正確さも要る。

不変区間の意味と中心の共有は確定している。旧 sandwich の中心省略は表示・意味保存の簡約であり、中心を捨てて head を照合する許可ではない。C675 の `Nat` キーにはこのソルバーの未知中心がない。次の完全性命題がこの入口に留まるか、中心付き入力を組み込むかは未決。推奨は閉じたキーの完全性を先に扱い、記号的 family の命題には中心共有を明示すること。 [§10.3.1](../../../spec/10-inference-core.md#L44-L54) · [§6.5](../../../spec/06-roles.md#L409-L411) · [旧 family 照合][oldFamily] · [旧 role 規則][oldRole] · [旧 sandwich][oldSandwich]

### 4. 捕捉との相関を残した行を、いつ具体化できる形にするか

```yulang
my both(f: _ -> [_] _) =
    my run = \g -> (f (), g ())
    ((\u -> run (\v -> flip::coin())), (\u -> run (\v -> other::coin())))
```

`run` の外側の `f` 由来の行は二つの使用で共有し、`g` 由来の局所行は使用ごとに異なる行へ具体化できる必要がある。二つの返却 closure の潜在行は、それぞれ共有行と `flip`、共有行と `other` の和を表せる。局所行まで共有すると、片方にしかない head が両方の潜在行へ伝播しうる。

- A. `run` の値境界で、捕捉された行を自由入力のまま残し、局所行だけを開いた記述として取り出す。各 let の時点で捕捉を引数にした主型 scheme を特徴付けられる。
- B. let の時点で捕捉と fresh 局所スロットを区別したまま、相関を含む制約の消去は外側の求解まで送る。`run` の局所行は二回の使用に別々に与える。完全性・主型性は外側の入口が返った時点で主張し、中間点では保存した scheme の意味を証明する。

§4.7、§10.5.1、§10.24 は一般化の適格性と共有の意味を決める。§5.5b の T3 観測がある場合は各 binding の一般化直前という決定も維持する。旧 handler 設計は fresh 行と hidden edge の複製を例示している。捕捉がある signed 残余で、相関の正確な消去を let の返却条件にするか、外側での返却条件にするかは決まっていない。推奨は B を出発点とし、既に消去できる局所成分で A と意味が一致することを示すこと。 [§4.7](../../../spec/04-types.md#L251-L284) · [§5.5b](../../../spec/05-effects.md#L144-L152) · [§10.5.1](../../../spec/10-inference-core.md#L160-L164) · [§10.24](../../../spec/10-inference-core.md#L844-L854) · [捕捉と具体化](../2026-11-07-common-inference-refinement.md#L207-L221) · [旧値制限][oldValue] · [旧 handler 設計][oldGen]

### 5. 実返却の全モデル再現と、上方閉包としての主型性

```yulang
my one = \x -> 1
```

宣言的にはこの関数値の即時行は空にでき、任意の追加行への弱化もできる。

- A. 任意の宣言的な結果を、値型の相互部分型と行の等号まで、返した代替の自由パラメータで再現する。例えば即時行が `{flip}` の上界も readback の値として必要になる。
- B. 主型 scheme の具体化がその宣言的結果以下であることを求める。即時行 `∅` の結果から弱化できるので、`{flip}` を readback するパラメータは必須でない。

§10.6 は生成 scheme の全解と solver の最小性を分け、§10.26.2 は旧断片に B の定理を与える。§10.24 の行部分には等号で復元できる例もある。I-141 の新しい signed core の返却型に A の強さを要求するかは未固定。推奨は公開される主型には B、内部の各求解段階には可能な範囲で A の回復補題を置くこと。 [§10.6](../../../spec/10-inference-core.md#L243-L253) · [§10.24](../../../spec/10-inference-core.md#L844-L854) · [§10.26.2–3](../../../spec/10-inference-core.md#L882-L911) · [旧 compact と残余保持][oldCompact]

## 再現

隔離 clone の `dot-sources` は証明コミット `18e312cf0` に detach した。以下は `dot-sources/lean` を作業ディレクトリとする。統合の `lean` tree は `2f04d99a36301dc5135cb54c0d37ccefd314a414`。`integration-closure.tsv` の211モジュールを統合と証明の両 tree に対して照合し、422 比較で差分なし。toolchain と Lake の設定も一致した。

```bash
lake -Kjobs=1 build --wfail +Yulang.I141ResolvedCoreSound676:olean
lake env lean -j 1 --trust=0 -DwarningAsError=true Yulang/I141ResolvedCore675.lean
lake env lean -j 1 --trust=0 -DwarningAsError=true Yulang/I141ResolvedCoreSound676.lean
set -o pipefail
lake env lean -j 1 --trust=0 -DwarningAsError=true Audit/I141C675.lean \
  | diff -u ../notes/design/i141-c675/strict-audit.txt -
lake env lean -j 1 --trust=0 -DwarningAsError=true Audit/I141C676.lean \
  | diff -u ../notes/design/i141-c676/strict-audit.txt -
lake env lean -j 1 --trust=0 -DwarningAsError=true \
  ../../notes/design/supervisor-audit-2026-12-07-c676/Probes.lean
```

C676 の保存出力には16実行と5公理表示があり、`erase_zero_universals_exact` は `propext` と `Quot.sound`、残る4宣言は許容された3公理だけを持つ。凍結・証明・専用監査と独自対照で `sorry`、`admit`、`native_decide` は使っていない。全体の Lean package・集約 Audit、Rust parser、source elaboration、実行時安全性は未検証。

[frozen]: https://github.com/momota1029/yulang/blob/8a359670a543066cfdd527d3f86e7e1ba8a49584/lean/Yulang/I141ResolvedCore675.lean#L28-L125
[claim]: https://github.com/momota1029/yulang/blob/8a359670a543066cfdd527d3f86e7e1ba8a49584/lean/Yulang/I141ResolvedCore675.lean#L145-L238
[rules]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectRecursiveSource.lean#L55-L186
[comp]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CorePresenceGenerationModel.lean#L28-L93
[common]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/Common.lean#L21-L142
[commonArrow]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/Common.lean#L166-L198
[interpret]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectDeclarationInterpretation.lean#L19-L55
[transport]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonSignedTransport.lean#L68-L104
[residual]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonSignedResidual.lean#L13-L28
[declaration]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectRequestGeneration.lean#L103-L134
[exact]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectRecursiveExact.lean#L35-L108
[exactEnd]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectRecursiveExact.lean#L508-L515
[packed]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectPackedClauses.lean#L96-L129
[prepare]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/CommonEffectPreparedGeneration.lean#L16-L30
[proof]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/lean/Yulang/I141ResolvedCoreSound676.lean#L18-L137
[design675]: https://github.com/momota1029/yulang/blob/8a359670a543066cfdd527d3f86e7e1ba8a49584/notes/design/i141-c675/README.md#L1-L30
[strict676]: https://github.com/momota1029/yulang/blob/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03/notes/design/i141-c676/strict-audit.txt#L17-L27
[handoff675]: https://github.com/momota1029/yulang/blob/c03ad78a4cd1846487674249cc375fd12ffd9640/notes/handoff/dots-cycle-675.md
[handoff676]: https://github.com/momota1029/yulang/blob/c03ad78a4cd1846487674249cc375fd12ffd9640/notes/handoff/dots-cycle-676.md
[oldGen]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/handler-row-subtraction.md#L727-L755
[oldReplay]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L302-L330
[oldCompact]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L346-L363
[oldFamily]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L279-L300
[oldDisplay]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/2026-07-03-hover-public-type-projection.md#L80-L108
[oldRole]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-06-02-role-system.md#L57-L87
[oldSandwich]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-06-06-invariant-type-sandwich.md#L5-L25
[oldValue]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-06-13-computed-fetch-value-restriction.md#L10-L33
