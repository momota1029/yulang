# Stage A — 有限木モデルの存在判定と再構成

**[計画 §4](../PLAN.md) の `realize` は、飽和・無衝突・全初期状態からの経路上の再訪禁止だけで成立した。** 逆に、同じ飽和・無衝突のもとで、有限木のモデルがあれば再訪は起きない。矢印の反変とレコードの幅・深さを含む。今回の定式化で反例はなく、§7 の単調性・再現に関する中止条件には当たらない。さらに、[元の辺からの実行可能な判定](#元の辺からの実行可能な判定)まで証明し、§7 の段階 A を完了した。

## 何を証明したか

[StageA.lean](StageA.lean) の名前空間は `StageA`。節点数 `n` とラベル数 `m` は任意の自然数で、関係 `R` はグラフ `g` のフィールドに入れた。中心命題の型は次のとおり。

```lean
theorem realize (sat : Saturated g) (nc : NoClash g) (ac : AcyclicFromRoots g) :
    ∃ v : Fin n → Tree m, RespectsConstructors g v ∧ ∀ x y, g.R x y → v x ≤ v y
```

| 定理 | 結論と証明の要点 |
|---|---|
| `tree_refl`, `tree_trans` | 木の順序の反射性と推移性。推移性は中間の木で帰納する。入力で比較が逆転しても中間の子が帰納法の対象になる。 |
| `accessible` | 各節点を出発点とする経路で現在の状態が履歴に入らなければ、各初期状態で子関係が整礎になる。節点の部分集合を列挙できることから履歴長を抑えた。兄弟間の共有を禁じていない。 |
| `mono` | 有効かつ整礎な二状態で、下界集合が拡大し上界集合が縮小すれば、組み上げた木は大きくなる。一方の状態の整礎性で帰納し、その状態を左右に置いた二命題を同時に示す。 |
| `fixed_next`, `reproduce` | 固定節点の各子状態は元の子番号の初期状態に等しい。分解・推移で一方の包含、親自身の反射辺で逆包含を得る。根も一致し、固定節点で木の等式が成立する。 |
| `realize` | 証人は `v x = B g (root g x) (accessible ac x)`。推移性から初期状態の包含を得て `mono` を適用し、固定根の等式には `reproduce` を使う。 |
| `descend`, `model_acyclic` | 上下界の間の木は、強制された各位置に次の上下界の間に入る直下の部分木を持つ。木の帰納法で状態の整礎性を導き、履歴への再訪を排除した。再訪時に同じ部分木が現れるという仮定は不要。 |

## 仕様との対応と仮定

- 木は根 `Head` と、その根に存在する位置だけに値を持つ子関数からなる。原子番号は `Nat`。レコードの定義域は `Fin m → Prop` で、同一ラベルに二つの値を持てない。有限の入力に現れるラベルを採番し、重複欄では先頭を残す想定。任意の有限ラベル集合を扱えるが、生の欄列からの変換や、ラベル全体を広げたときのモデルの移送は未証明。
- `fixed` が偽の節点は自由変数。自由節点の根や存在しない位置の子番号は比較に使わない。子番号を全域関数にするため、未使用位置には親自身を置ける。発行器固有の制限や、元の節点グラフの非循環性は仮定していない。
- `Saturated` は反射・推移・両端にある子の分解、`NoClash` は左下端・右上端以外の固定根の種類と幅を要求する。最小の閉包である必要はない。`Good` は両集合の要素が所定の固定境界で、全下界から全上界へ辺があること。初期状態と子遷移で証明しており、`realize` の追加仮定にはならない。
- `View` は下界が空なら両側が空でも下端、次に上界が空なら上端を選ぶ。両側があるとき `Need` は上界の**どれか**が持つ位置を要求する。矢印入力では `FromLo` と `FromHi` が親の上下界を交換する。

## 検証

作業ディレクトリは `notes/design/astra-fresh-plan-2026-12-12/stageA/`。Lean は `leanprover/lean4:v4.35.0`、インポートは `Std` のみ。

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true StageA.lean
lake env leanchecker StageA
```

`lake build` は設定済みの Lean テスト経由で成功（1 件成功、0 件失敗）。後の二コマンドも終了コード 0。ファイル末尾の `#print axioms` の出力は以下のとおり。

```text
'StageA.tree_refl' depends on axioms: [propext]
'StageA.tree_trans' depends on axioms: [propext]
'StageA.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.fixed_next' depends on axioms: [propext, Quot.sound]
'StageA.reproduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.model_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorry` を残した箇所はない。`native_decide` も使っていない。`lean_doc_check` ではこのファイルは検査未完了に分類されたため、公開宣言の説明はソース上で点検した。

## 元の辺からの実行可能な判定

**任意の有限平坦グラフで、`StageA.decide` は固定節点と元の全辺を同時に満たす有限木の割当てが存在するとき、かつそのときに限り `true` を返す。** 利用時は `import StageA.Search` とする。節点数 `n`、ラベル数 `m` はともに任意で、入力に飽和・無衝突・非循環の仮定はない。

```lean
theorem decide_iff (g : Input n m) :
    decide g = true ↔ ∃ v : Fin n → Tree m, RespectsConstructors g.original v ∧
      ∀ i j, (i,j) ∈ g.edges → v i ≤ v j
```

[StageA/Saturation.lean](StageA/Saturation.lean) の `Input n m` は `fixed : Fin n → Bool`、`head : Fin n → Label m`、`atPort : Fin n → Port m → Fin n`、`edges : List (Fin n × Fin n)` を持つ。レコードの欄集合は `Fin m → Bool`。`g.original` は元の辺の所属を、`g.onTable r` は表 `r : Fin n → Fin n → Bool` の真の成分を関係とする。同じ節点情報を使うので、両者の `RespectsConstructors` は定義上等しい。

### 閉包と衝突

`closure` は反射・推移・両端が固定の共通位置での分解を一巡ごとに表に格納する。入力位置の辺だけを逆向きにする。新しい辺があれば欠けた対の数が厳密に減る（`progress`）。変化が止まってから根の種類と右の要求欄を調べる。衝突する場合も閉包自体には最小性が成り立つ。

| 定理 | 主張 |
|---|---|
| `closure_spec` | `g.onTable (closure g)` は飽和し、元の全辺を含む。元の辺を含み `Saturated (g.graph q)` を満たす任意の命題値の関係 `q` に閉包は含まれる。 |
| `saturate_spec` | `saturate g = some r ↔ r = closure g ∧ NoClash (g.onTable r)`。 |
| `saturate_sound` | 固定節点の等式と元の全辺を満たす任意の `v` について、閉包は無衝突で、同じ `v` が閉包の全辺を満たす。木の比較が誘導する関係の飽和を `tree_refl`、`tree_trans`、`project` から示し、最小性を適用した。 |
| `clash_no_model` | `saturate g = none` なら固定節点と元の全辺を満たす割当ては存在しない。 |

### 探索と既存の証明との接続

[StageA/Search.lean](StageA/Search.lean) では上下界を二つの `Fin n → Bool` で持つ。`start_read` と `advance_read` で初期状態と遷移が `root` と `next` に一致することを示した。無衝突かつ `Good` な状態では、下界があり、いずれかの上界がその位置を持つことが、`shape` にその位置があることと同値になる（`follow_iff`）。`root_good` と `next_good` が飽和のもとでこの前提を保証する。

`visit` は現在の経路の祖先と全ビットを比較する。再訪なら拒否し、初訪問なら履歴に加えて必要な各子を調べる。兄弟の訪問履歴は混ぜない。尺度は全ビット対の列挙から履歴を除いたリストの長さで、少なくとも現在の対が消える（`fewer`）。列挙は停止証明だけに使う。飽和にも探索にも燃料や深さの打切りはない。

```lean
theorem search_iff (g : Input n m) (r : Matrix n)
    (sat : Saturated (g.onTable r)) (nc : NoClash (g.onTable r)) :
    search g r = true ↔ AcyclicFromRoots (g.onTable r)
```

順方向は任意の `Path` に成功した探索呼び出しを対応させて再訪を排除した。逆方向は探索の再帰に沿って `Path` を延ばした。`decide_iff` の順方向では、成功した表に `search_iff` と `realize` を適用し、得た比較を元の辺に制限する。逆方向では衝突を排除し、`saturate_sound` で閉包へ移したモデルに `model_acyclic` と `search_iff` を適用する。

### 実行例

[StageA/Examples.lean](StageA/Examples.lean) で `#eval` の出力を `#guard_msgs` で固定し、全 12 件が一致した。特記のない行は `StageA.decide` の結果。

| 入力 | 結果 |
|---|---|
| `{f:{f:⊥}} ≤ X ≤ {f:X}` | `true` |
| `{f:{f:⊤}} ≤ X ≤ {f:X}` | `false` |
| 下界なしで `X ≤ {f:X}` | `true` |
| §6 の `h h` による矢印の降下 | `(saturate selfApp).isSome` は `true`、判定は `false` |
| `(⊤ → ⊥) ≤ (⊥ → ⊤)` | `true` |
| 矢印の入力と出力で同じ子を共有 | `true` |
| `int ≤ bool` | `false` |
| `{f:int,g:bool} ≤ X ≤ {f:int}, X ≤ {g:bool}` | `true` |
| `{f:int} ≤ {g:bool}` | `false` |
| 二欄の例で下界の f だけを bool に変更 | `false` |
| 節点もラベルもないグラフ | `true` |

`h h` は左右の本体から `d ≤ (u → r), d ≤ u, D ≤ (U → R), D ≤ U` を置き、`(D → R) ≤ d` を加えた 9 節点の例。飽和後の探索で拒否された。式からの制約発行はこの試験に含めていない。

### 追加検証と公理監査

`lakefile.toml` のビルド対象にサブモジュールを追加した。`lake build` は設定済み Lean テストで成功（1 件成功、0 件失敗）。次の二つの検査も各 4 ファイル・モジュールで終了コード 0。

```sh
for f in StageA.lean StageA/Saturation.lean StageA/Search.lean StageA/Examples.lean
do
  lake env lean --trust=0 -DwarningAsError=true "$f"
done
for mod in StageA StageA.Saturation StageA.Search StageA.Examples
do
  lake env leanchecker "$mod"
done
```

`#print axioms` の追加出力は次のとおり。

```text
'StageA.closure' depends on axioms: [propext, Quot.sound]
'StageA.saturate' depends on axioms: [propext, Quot.sound]
'StageA.closure_spec' depends on axioms: [propext, Quot.sound]
'StageA.saturate_spec' depends on axioms: [propext, Quot.sound]
'StageA.saturate_sound' depends on axioms: [propext, Quot.sound]
'StageA.clash_no_model' depends on axioms: [propext, Quot.sound]
'StageA.search' depends on axioms: [propext, Quot.sound]
'StageA.decide' depends on axioms: [propext, Quot.sound]
'StageA.search_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageA.decide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

実行関数に `Classical.choice` と `sorryAx` の依存はない。証明では既存の非計算的な `shape` と `B` を使う。`sorry` と `native_decide` は使っていない。

文書検査の `lean_doc_check` は 4 ファイルとも検査未完了とし、`tab_get` に説明欠落を報告した。ソースの宣言直前に説明があり、ビルド済み環境でも `Lean.findDocString?` が `StageA.tab_get` に対して `some (表への格納で値は変わらない。 )` を返すことを確認した。

### 完了範囲

[計画 §7](../PLAN.md) の段階 A は、有限個の節点・ラベルを持つ平坦グラフについて完了した。返すのは存在判定の真偽で、証人の木を出力する機能はない。状態の候補は最大 `2^(2*n)` 個で、異なる経路から同じ状態を調べ直す。実用規模での性能は未評価。木式からの平坦化、§3 の意味論との往復は段階 B に残る。発行器や凍結版の推論定理との接続も未検証。
