# Stage B — 閉型と有限木の順序、発行形の存在判定

**[計画 §7](../PLAN.md) の段階 B は完了した。** 発行形のスキームについて、計算可能な `decideScheme` が成功することと、凍結版の `Scheme.Instance` を満たす型が存在することを Lean で同値と示した。入口は `import Flatten`。後半の「発行形から判定器まで」に追加の定義・検査・段階 C への条件を記す。

## 前半の記録（閉型の橋渡し）

**[計画 §3](../PLAN.md) の閉型に関する四つの主張は成立した。** 木から全表の条件を復元する `embed_G` は、任意の二極・任意の表について木の比較から直接従う。交差を入力に残した λ の一行でも存在同値が成り立つ。この範囲で [§7](../PLAN.md) の中止条件 2（復元に任意の全表比較の探索が必要）は発動しない。この時点では発行形全体の `reduce_exact` と平坦化を残していた。

## 前半の検証対象

- [Goal/Spec.lean](Goal/Spec.lean) は `git -C /home/momota1029/yulang-c633-audit-2026-12-05/integration show origin/integration/m1-final:goal/Goal/Spec.lean` の出力をそのまま保存した。以後変更していない。`sha256sum Goal/Spec.lean` の結果は指定値と一致した。

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  Goal/Spec.lean
```

- Lean は `leanprover/lean4:v4.35.0`。Mathlib 依存なし。入口は `import StageB`。
- 前半では [Trees.lean](Trees.lean) の先頭に [Stage A](../stageA/StageA.lean) の 1–93 行をコピーし、`StageA.Tree m`、`Tree.Le`、反射性と推移性を同じ定義で使った。後半でコピーを共通の import に切り替え、`StageA.decide_iff` に接続した。

## 正規化とラベル

[Normal.lean](Normal.lean) の `N m` は任意の極 `p` の `Ty Empty p` を受け取る。原子番号は `int = 0`、`bool = 1`、`unit = 2`、`nominal n = n + 3`。ラベルは Spec の自然数を保ち、`l < m` なら `⟨l, 証明⟩ : Fin m` とする。入力に現れる最大ラベルに 1 を足した値を使える。ラベルがなければ 0 でよい。疎な番号は詰めていない。

`lookup` は欄列を先頭から調べ、最初の一致で止まる。`N` は範囲外のラベルを各深さで捨てる。`spanTy` は隠れる重複欄も含めた上界で、各型の全ラベルを残す十分条件は `spanTy t ≤ m`。和を `join`、交差を `meet` に写し、矢印では入力の極を反転する。

[Trees.lean](Trees.lean) で同時に示した普遍性は、任意の `a b c : Tree m` について次のとおり。

```lean
join_le : join a b ≤ c ↔ a ≤ c ∧ b ≤ c
le_meet : a ≤ meet b c ↔ a ≤ b ∧ a ≤ c
```

各左辺に反射性を使えば上界・下界であることも従う。矢印の上限は入力の下限と出力の上限、下限はその双対。レコードの上限は共通欄、下限は両方の欄を集め、共通欄で子の上下限を使う。異種の根は上下端の例外を先に処理する。`join` と `meet` は存在証明から選び、`embed` はレコードの定義域への所属を古典的に判定する。`N` を含めて非計算的な証明用の構成である。後半の実行判定器はこれらの非計算的な構成を呼ばない。

## 全表への復元

[Bridge.lean](Bridge.lean) では Spec の非公開の `Guarantees` と同じ量化を使った。`instance_iff` は `Scheme.Instance` の割当て、各スロットの対条件、全制約、結果の等式を保ったまま対条件を `Gstar` に置き換えた同値で、証明は `Iff.rfl`。

```lean
G c x y    := ∀ k t, Probe.holdsAt c k y t → Probe.holdsAt c k x t
Gstar x y  := ∀ c, G c x y
N_embed    : N m (embed p a) = a
embed_G    : a ≤ b → Gstar (embed p a) (embed q b)
embed_G_iff : Gstar (embed p a) (embed q b) ↔ a ≤ b
G_sub      : Gstar P Q → Subtype P Q
embed_sub_iff : Subtype (embed .producer a) (embed .producer b) ↔ a ≤ b
```

ここで `p q` は独立に任意の極、`a b : Tree m`、`P Q : MonoTy`。矢印の `G_arrow` は入力で逆向きの `G CastTable.empty`、出力で元の表の `G c` を要求する。深さ 0 では実引数の検査がない。深さ `k+1` では、深さ `k` の期待領域の観測を空表で移し、実引数を読む表 `c` を保つ。レコードでは右の各欄の存在から幅条件で左の欄を得る。この帰納法に表の列挙はない。

## 空表と忘却

[StageB.lean](StageB.lean) で次を示した。`D : Demand`。すべての表・観測・深さの量化は Spec のまま。

```lean
accept0 : spanTy P ≤ m → spanTy D ≤ m →
  (Accepts CastTable.empty P D ↔ N m P ≤ N m D)

accept_forget : Accepts CastTable.empty P D → N m P ≤ N m D
sub_forget    : Subtype P Q → N m P ≤ N m Q
pair_forget0  : G CastTable.empty D P → N m D ≤ N m P
pair_forget   : Gstar D P → N m D ≤ N m P
```

- `accept0_full` は `m = max (spanTy P) (spanTy D)` として、任意の閉型対について前提なしで同値を与える。小さすぎる範囲では要求欄が消え得るので、逆向きに範囲の仮定を置いた。
- `accept0` は二型の大きさの和で帰納した。左の和・右の交差は両枝に分解する。矢印 `(U → V)` と `(A → B)` の比較から、深さ `k+1` の `call A trivial` で深さ `k` の入力比較を得る。出力には実引数 `never` を使う。レコードは `records` で根を、`field l trivial` で欄の存在を区別し、同じ先頭欄に任意の観測を移す。右が `never` なら左の根が通せない観測を選べる。
- `sub_forget` は空表で `embed .demand (N m Q)` を試す。`pair_forget0` は `embed .producer (N m D)` が `D` を受理することと、`P` が `embed .demand (N m P)` を受理することの間に対条件を挟む。生の要求の観測集合が正規化で保存されるとは仮定していない。
- **忘却の四定理は任意の `m` で成立する。** 証人だけに現れる欄があってもよい。[Restrict.lean](Restrict.lean) の `cut e`（`e : m ≤ n`）は各深さで範囲を縮める。上下への拡張で余分な欄をそれぞれ省くか、下端で満たす。矢印入力では上下を交換する。この二つの随伴から単調性と上下限の保存を得た。`cut_N` は `cut e (N n t) = N m t`。まず両型を覆う大きい範囲で示した不等式を `restrict_N` で入力側の範囲へ移せる。

## 右辺の和と λ 行

**右辺の和への一般化には反例がある。** [Bridge.lean](Bridge.lean) の `union_counterexample` で次の連言を任意の `m` について証明した。

```lean
N m (.any : MonoTy) ≤ N m (.union .int .bool) ∧
  ¬ Subtype .any (.union .int .bool)
```

異なる二原子の上限は上端になる。一方、`onlyIB` は `int → bool` だけを許す表で、同一の頭は Spec により常に通る。和の両枝は要求 `bool` を受理し、`any` は深さ 0 の `bool` 観測を通せない。計画どおり、復元時に和を持つ右辺を許さない制限を保つ必要がある。

[Plain.lean](Plain.lean) の `Plain` は隠れた欄を含む全深さで和・交差がないことを表す。`plain_embed` で両極の埋め戻しがこの条件を満たすと示した。`plain_round` は範囲内の `Plain` な型と同極への埋め戻しの間で双方向の `Gstar` を与える。`plain_G` は両辺がこの条件を満たすとき、欄の順序や重複が異なっても正規化後の比較から全表の包含を戻す。

さらに `xs : List Demand`、`b z : MonoTy` とし、`xs` の各項と `b,z` がすべて `Plain` かつ `spanTy ≤ m` のとき、[StageB.lean](StageB.lean) の `lambda_iff` は次の一行の存在同値を与える。

```lean
Subtype (.arrow (requirements xs) b) z ↔
  ∃ a : Tree m, (∀ d ∈ xs, a ≤ N m d) ∧ arr a (N m b) ≤ N m z
```

`requirements xs` は `xs.foldr Ty.inter .any`。空列も含む。順方向は交差全体の正規化を補助木に選ぶ。逆方向は各項の比較から `requirements_G` で入力の空表条件を得て、`lambda_sub` で全表の部分型を復元する。ここでの交差列は右結合で末尾が `any` の形に限った。

## 前半終了時に残った作業

今回閉じたのは閉型、スロットの対条件、代入後の一行に関する主張。発行形の構文と代入の対応、複数行で同じ割当てを共有する `reduce_exact`、補助変数の採番、木式から平坦グラフへの変換、`decide_iff` との合成は未証明。発行器が常にこの形を守ること、推論の健全性・完全性・主型性、実行性能も未検証。§3 の復元で懸念された全表比較は、ここで扱った行では構造的に解消できた。発行形全体への適用は次の証明課題になる。

## 前半のビルドと公理監査

作業ディレクトリは `stageB/`。設定済み Lean スイートの `lake build` は 1 件成功、失敗 0 件。次の検査は Spec を含め各 7 件とも終了コード 0。

```sh
for mod in Goal.Spec Trees Normal Bridge Plain Restrict StageB
do
  file="$mod.lean"
  if [ "$mod" = Goal.Spec ]; then file=Goal/Spec.lean; fi
  lake env lean --trust=0 -DwarningAsError=true "$file"
  lake env leanchecker "$mod"
done
```

`lean_doc_check` は 7 ファイルを検査未完了とし、`trivial_holds` の説明欠落を報告した。ソースに説明があり、ビルド済みの `StageB.trivial_holds` について `Lean.findDocString?` が `some (自明な観測は常に通る。 )` を返すことを確認した。

各ファイルの末尾で非公開補題を含む定理 107 件と定義 4 件を `#print axioms` で検査した。依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。`sorry`、`native_decide` の使用はない。

<details>
<summary>全 111 件の出力</summary>

```text
'_private.Trees.0.StageA.head_ext' depends on axioms: [propext, Quot.sound]
'StageA.tree_refl' depends on axioms: [propext]
'StageA.tree_trans' depends on axioms: [propext]
'StageB.byTree' depends on axioms: [propext, Quot.sound]
'StageB.bot_le' depends on axioms: [propext]
'StageB.le_top' depends on axioms: [propext]
'StageB.atom_le' depends on axioms: [propext]
'StageB.arr_le' depends on axioms: [propext]
'StageB.recd_le' depends on axioms: [propext, Classical.choice]
'StageB.splitTree' depends on axioms: [propext, Quot.sound]
'StageB.top_not_bot' depends on axioms: [propext]
'StageB.top_not_atom' depends on axioms: [propext]
'StageB.top_not_arr' depends on axioms: [propext]
'StageB.top_not_recd' depends on axioms: [propext]
'StageB.atom_not_bot' depends on axioms: [propext]
'StageB.atom_not_arr' depends on axioms: [propext]
'StageB.atom_not_recd' depends on axioms: [propext]
'StageB.arr_not_bot' depends on axioms: [propext]
'StageB.arr_not_atom' depends on axioms: [propext]
'StageB.arr_not_recd' depends on axioms: [propext]
'StageB.recd_not_bot' depends on axioms: [propext]
'StageB.recd_not_atom' depends on axioms: [propext]
'StageB.recd_not_arr' depends on axioms: [propext]
'_private.Trees.0.StageB.recordBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Trees.0.StageB.boundsBot' depends on axioms: [propext, Quot.sound]
'_private.Trees.0.StageB.boundsTop' depends on axioms: [propext, Quot.sound]
'_private.Trees.0.StageB.arrowBounds' depends on axioms: [propext, Quot.sound]
'_private.Trees.0.StageB.atomBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Trees.0.StageB.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.join_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.le_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.lookup_lt' depends on axioms: [propext, Quot.sound]
'StageB.lookup_child' does not depend on any axioms
'StageB.lookup_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_atom' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_arr' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_recd' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Normal.0.StageB.lookup_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.lookup_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Normal.0.StageB.span_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.span_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Normal.0.StageB.recd_ext' depends on axioms: [propext, Quot.sound]
'StageB.N_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.N' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.G_sub' depends on axioms: [propext]
'StageB.instance_iff' depends on axioms: [propext]
'StageB.trivial_holds' depends on axioms: [propext]
'StageB.never_holds' depends on axioms: [propext]
'StageB.G_any' depends on axioms: [propext]
'_private.Bridge.0.StageB.step_field' depends on axioms: [propext, Quot.sound]
'StageB.holds_field' depends on axioms: [propext, Quot.sound]
'StageB.G_record' depends on axioms: [propext, Quot.sound]
'StageB.G_arrow' depends on axioms: [propext]
'_private.Bridge.0.StageB.G_atom' depends on axioms: [propext]
'StageB.embed_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.G_union' depends on axioms: [propext]
'StageB.G_inter' depends on axioms: [propext]
'StageB.G_arrow0' depends on axioms: [propext]
'StageB.G_record_iff' depends on axioms: [propext, Quot.sound]
'StageB.union_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Plain.0.StageB.plain_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.plain_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Plain.0.StageB.plain_lookup' depends on axioms: [propext, Quot.sound]
'StageB.G_trans' depends on axioms: [propext]
'_private.Plain.0.StageB.roundRecord' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.plain_round' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.plain_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.requirements_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.lambda_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Restrict.0.StageB.cut_bot' depends on axioms: [propext]
'_private.Restrict.0.StageB.cut_top' depends on axioms: [propext]
'_private.Restrict.0.StageB.cut_atom' depends on axioms: [propext]
'_private.Restrict.0.StageB.cut_arr' depends on axioms: [propext]
'_private.Restrict.0.StageB.cut_recd' depends on axioms: [propext]
'_private.Restrict.0.StageB.grow_bot' depends on axioms: [propext]
'_private.Restrict.0.StageB.grow_top' depends on axioms: [propext]
'_private.Restrict.0.StageB.grow_atom' depends on axioms: [propext]
'_private.Restrict.0.StageB.grow_arr' depends on axioms: [propext]
'_private.Restrict.0.StageB.grow_recd' depends on axioms: [propext]
'_private.Restrict.0.StageB.adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.cut_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.cut_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.cut_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.cut_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.restrict_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactRecord' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactInter' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.normArrow' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactArrow' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactNominal' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.exactAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.accept0' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.accept0_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.testDemand' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.sub_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.pair_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.accept_forget' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.sub_forget' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.pair_forget0' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.pair_forget' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_G_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.embed_sub_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.StageB.0.StageB.requirements_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.lambda_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## 発行形から判定器まで

**[計画 §5 の 2・4](../PLAN.md) を任意の節点数・スロット数で証明した。** スキームの空性だけを判定する。発行形の仮定は `reduce_exact` と `decideScheme_iff` に必要で、木式の平坦化と判定には不要である。

```lean
-- namespace StageB, {s : Scheme}, {n : Nat}
reduce_exact (h : EmittedShape s) :
  TreeSat (lower s) ↔ ∃ t, s.Instance t

flatten_iff (es : Rows n) :
  TreeSat es ↔ ∃ w, GraphModel (flatten es) w

treeDecide_iff (es : Rows n) :
  treeDecide es = true ↔ TreeSat es

decideScheme_iff (h : EmittedShape s) :
  decideScheme s = true ↔ ∃ t, s.Instance t
```

### 判定する形と補助変数

[Lower.lean](Lower.lean) の `EmittedShape s` は `s.bounds` の全行に対する Bool 検査を命題にしたもの。計算可能な `Decidable` がある。

- `accepts` の両辺と通常の `subtype` の両辺は、矢印の入出力・重複して隠れる欄を含め、全深さで和も交差も持たない。
- `subtype (.arrow u b) (.param z)` だけは `parts u` で入力の最外の交差を開く。結合順は任意で、`any` は取り除く。各項と出力 `b` は単純でなければならない。右がスロット以外の矢印行にはこの例外を適用しない。
- `s.body` は制限しない。証人の型を存在量化しており、全行と対条件を満たす代入があれば同じ代入で本体を評価した型を選べる。指定された型がインスタンスかを判定する定理ではない。

`lower s : Rows s.parameters` は木式の対のリスト。全スロットで `Key.d i ≤ Key.p i` を入れる。開型中の変数は出現の極で選ぶ。上記の矢印行は行位置 `k` で `a = Key.aux k` を一つ確保し、`(a → b) ≤ p_z` と各項への `a ≤ D` に移す。単独項も同じ扱いで、空列なら矢印の辺だけが残る。同じ内容の二行も位置が異なり、両極の変数とは構成子が異なる。ほかの二種の行は両辺をそのまま木式に移す。

### 存在同値の両方向

[Reduce.lean](Reduce.lean) の `eval_subst` は、代入と木の割当てが全スロットの両極で正規化後に一致するとき、単純な開型の木式評価が代入後の `N` に等しいことを示す。`eval_fields` は先頭一致を保つ。ラベルの番号は自然数のままで、`width es` は全辺の両端で使う最大ラベルに 1 を加えた値（欄がなければ 0）。`covers` が隠れた欄を含めて範囲を保証する。本体にしかないラベルは不等式に現れない。

1. **Spec から木へ。** `project` は元の同一代入を両極で正規化し、λ 行には代入後の入力全体の `N` を選ぶ。`pair_forget`、`sub_forget`、`accept_forget` は任意の範囲に適用できるので、元の証人にしかない欄は問題にならない。`Row.forget` は各交差項への下限の不等式も取り出す。元の代入が単純であるとは仮定しない。
2. **木から Spec へ。** `restore` は両極に `embed` を使い、対条件を `embed_G` で戻す。`restored` は代入後の単純性と範囲を示す。`Row.recover` は通常行に `plain_G` と `G_sub`、受理行に `accept0` を使う。λ 行では各項の比較から `G_inter`、`G_any` により元の括弧のまま入力の空表条件を復元し、`G_arrow` と出力側の全表条件を合成する。前半の `lambda_iff` が要求した右結合・末尾 `any` の仮定は不要になる。補助木は Spec の代入に追加しない。

### 平坦化と実行

[Flatten.lean](Flatten.lean) の `catalog` は両端の全部分式を集め、構文的に等しいものを共有する。`number` は最初の一致を使う。表の末尾に予備の下端を一つ置くため、空の列にも番号の取扱いを定義できる。実際の端点と存在する子はすべて表内にある。レコードの子番号は `Spine.pick` で先頭欄だけを参照する。

`flatten es : StageA.Input ((catalog es).length + 1) (width es)` は変数だけを自由節点にする。根・子番号の表を先に計算し、`cache_eq` で保存前と同じグラフであると示した。`GraphModel` は `RespectsConstructors g.original w` と、元の全辺での `w i ≤ w j` の連言。順方向は全節点に部分式の評価値を与える。逆方向は変数番号だけから割当てを作り、固定節点の等式を使って真部分式に帰納し、各端点の評価値を回収する。`StageA.decide_iff` に直接つないだ。`decideScheme` は形の検査が失敗すると `false` を返す。範囲外での `false` は非存在を意味しない。

Stage A はパス依存を追加せず、[StageA.lean](StageA.lean)、[StageA/Saturation.lean](StageA/Saturation.lean)、[StageA/Search.lean](StageA/Search.lean) の三つを証明ごとコピーした。各 SHA-256 は対応する原本と一致した。[Trees.lean](Trees.lean) の冒頭の重複定義を `import StageA` で置き換え、[Normal.lean](Normal.lean) の `recd_ext` を公開した。閉型の橋渡しだけなら引き続き `import StageB` で使える。

### 実行例

[Examples.lean](Examples.lean) で六入力の `EmittedShape` と、範囲外の三例（右辺の和、欄内の交差、右辺がスロットでない交差入力）の不成立を Lean で確認した。以下は `#guard_msgs` 付き `#eval` の結果。いずれも手書きの行である。

| 入力 | 判定 | 確認したこと |
|---|---|---|
| `h = λx. x x` | `true` | 二つの要求を交差させ、末尾の `any` を落とす。 |
| `h h` の降下 | `false` | `(StageA.saturate (flatten (lower hh))).isSome` は `true`。衝突検査を通り、探索で拒否された。 |
| `{f:{f:never}} ≤ X ≤ {f:X}` | `true` | 下端で有限鎖を閉じられる。 |
| `{f:{f:any}} ≤ X ≤ {f:X}` | `false` | 同じ循環で下界の末端だけを変えた。 |
| `{f:int,f:bool} ≤ X ≤ {f:int}` | `true` | 先頭欄の要求を満たす。 |
| `{f:int,f:bool} ≤ X ≤ {f:bool}` | `false` | 後続の同名欄は選べない。 |

`h h` は降下を調べるため、中継スロットを省いて結果の上界を `any` にした七スロットの例。左右の三スロットずつに外側の入力を加えた。発行器がこの列を返すという主張は含まない。欄の例では `f = 2` として疎なラベルを使った。

### 検証と公理

`stageB/` の設定済み Lean スイート（`lake build`）は成功 1、失敗 0。次の 14 モジュールで各検査の終了コードは 0。最終変更のあった `Reduce`、`Flatten`、`Examples` は変更後に再実行した。

```bash
set -e
for mod in Goal.Spec StageA StageA.Saturation StageA.Search Trees Normal Bridge Restrict Plain StageB Lower Reduce Flatten Examples; do
  file="${mod//./\/}.lean"
  printf 'lean %s\n' "$file"
  lake env lean --trust=0 -DwarningAsError=true "$file"
  printf 'leanchecker %s\n' "$mod"
  lake env leanchecker "$mod"
done
sha256sum Goal/Spec.lean StageA.lean StageA/Saturation.lean StageA/Search.lean
```

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  Goal/Spec.lean
19e9a70bcfd56f4d06accfa3ece0201b6a809efa9cba108a51762d05c8949d7a  StageA.lean
457ff7b6d392f68e7b307ec28913de170722e009fcb18dcf23e916522f41f756  StageA/Saturation.lean
c27a1f8ed61968b6409976eae298fbf3d24c4798c36e6f271ff1bb3a995963bd  StageA/Search.lean
```

追加部分の `#print axioms` 出力は次のとおり。

```text
'StageB.EmittedShape' depends on axioms: [propext, Quot.sound]
'StageB.lower' depends on axioms: [propext, Quot.sound]
'StageB.eval_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.restored' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.Row.forget' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.Row.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.reduce_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.Term.nodes' depends on axioms: [propext]
'StageB.Term.down' depends on axioms: [propext]
'StageB.instDecidableEqTerm' does not depend on any axioms
'StageB.instDecidableEqKey' does not depend on any axioms
'StageB.catalog' depends on axioms: [propext]
'StageB.number' depends on axioms: [propext]
'StageB.entry' depends on axioms: [propext]
'StageB.width' depends on axioms: [propext]
'StageB.flatten' depends on axioms: [propext]
'StageB.flatten_iff' depends on axioms: [propext, Quot.sound]
'StageB.treeDecide' depends on axioms: [propext, Quot.sound]
'StageB.treeDecide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageB.decideScheme' depends on axioms: [propext, Quot.sound]
'StageB.decideScheme_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

実行経路に `Classical.choice` と `sorryAx` はない。証明も指定の三公理の範囲に収まる。`native_decide` は使っていない。`lean_doc_check` は 14 ファイルを検査未完了とし、既存の `trivial_holds` とコピー元からの `tab_get` に説明欠落を報告した。両方ともソースの宣言直前に説明があり、文書検査の合格は主張しない。

### 判定と段階 C に残る責務

**段階 B の中止条件には当たらない。** 全表の条件を構造的に復元でき、実行時に表を探索しない。発行形での反例は見つからず、存在同値を上記の量化で閉じた。前半の `union_counterexample` は引き続き形の制限の理由になる。

段階 C では少なくとも `emit Γ e = some s → EmittedShape s` を証明する。署名や注釈から和・交差を混入させず、枝の合流や生成結果の拡大に新しい結果スロットを使い、交差を λ 行の左入力の最外だけに置く。隠れる欄を含む全行の発行、番号の範囲・新鮮性、束縛と値 let の捕捉、同一代入による本体と全行の対応も発行側で示す必要がある。目標は型ごとの `Typing Γ e t ↔ ∃ s, emit Γ e = some s ∧ s.Instance t`。この発行定理、公開入口の三定理、実用規模の性能は今回の検証範囲外である。
