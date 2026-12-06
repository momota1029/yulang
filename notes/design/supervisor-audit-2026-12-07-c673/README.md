# C673 の I-139 定理の独立監査（2026-12-07）

`Dots.I139.C673.ScopedDeclaredAstRelayAllRowsI139C673` の両方向は、固定された Lean の `Ast` と `meaning` に対して成立する。I-139 への適合は **Partial**。受け手・field・行位置は宣言から引けるようになった。独立性の要件は満たしていない。`meaning` が実行側と同じ可視宣言の平坦化を呼ぶ。また、モジュール名を無視する可視性と一律の同名拒否では、仕様の字句名前解決を扱えない。 [I-138](../../plan/dots-inbox.md#L1728-L1740) · [I-139](../../plan/dots-inbox.md#L1742-L1758) · [常設指示](../../plan/dots-standing-orders.md#L74) · [C672 の独立監査](../supervisor-audit-2026-12-06-c672/README.md)

## 判定

| 項目 | 判定 | 証拠 |
| --- | --- | --- |
| 1. 固定 | Pass | 固定・証明コミットと公開先端で Lean ファイルの blob が一致する。C673 の各コミットで、周開始前からあるファイルへの変更は心拍のみ。 |
| 2. 入力と持ち込み | Partial | 量化は AST と元 binder 宣言上の任意の行割当てのみ。候補・勝者・K2・辞書・端点・制約・解は入力にない。受け手・field・binder は名前で照合する。family に限り、呼び出しと宣言に入力された `Nat` が直接照合と行の同一性を担う。 |
| 3. 宣言的判断の独立性 | Fail | `UniqueHit` と `VisibleAt` は独立な帰納関係。固定した `ResolvedAt` は `Header` と `HeadDeclared` を通じて実行側の `visibleDecls` を呼ぶ。生成・求解・singleton 検査からの独立性は保たれている。 |
| 4. I-138・I-139 と仕様 | Partial | 共変の向き、共有 binder、明示空上限、未拘束行、operation の族は断片で確認した。祖先の Bool を通過条件にする走査は仕様の字句可視性全体と異なる。同一 scope の `my` の再束縛も表せない。field の可視一意性は I-139 の要件に合うが、同名宣言をどう扱うかは言語仕様上の確認事項。 |
| 5. 両方向と独立対照 | Pass | 独自 AST で真部分集合の受理と逆向きの排除、13 個の拒否、純粋な本体、未使用行、binder の置換、不可視の同名 operation を確認した。 |
| 6. 厳格ビルドと公理 | Pass | Lean 4.35.0。厳格リプレイと Matrix は公開出力に完全一致。固定定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` のみ。 |
| 7. 周報の範囲と方針 | Partial | 一呼び出し・一 binder scope に範囲を絞り、I-134 の字句状態・owner・lexer・CST の予定を撤回している。周報の「実行側の走査から分離」は固定した判断の依存と一致しない。 |

## リビジョンと量化

- 監督側の親は `39d92e1168f693ada2279980839238530bcaa731`。origin から `timeout 60` 付きで `integration/m1-final` を clone し、`work/dots-main` を fetch した。watch ref への切替は不要だった。公開先端 `63d69d6dad3a2e51f9fb58e5f4aa368f148e987c` は detached worktree に置いた。
- 固定・証明は `f5a190b7e3dbb3933e78c30fb1e459d04ebb602d`。公開先端までの変更は Matrix、ログ、周報の追加と心拍。固定 Lean ファイルは両時点で `7b8a75346d579e14df6c814d49800b5b7da0c081`。C672 の固定ファイルは `3154f6ee55dd7b19733d73aa448cf1226579e815` と公開先端で `fadf966ce165d11445ef07686d5271ad865377e2`。`notes/design/i138-c672/` にも差分がなく、周開始時点から公開先端まで旧 Lean ファイルへの変更はない。旧 C672 の定理と監督側の対照 2 ファイルは各固定 blob を照合して再実行した。 [固定コミット](https://github.com/momota1029/yulang/commit/f5a190b7e3dbb3933e78c30fb1e459d04ebb602d) · [C673 周報](https://github.com/momota1029/yulang/blob/63d69d6dad3a2e51f9fb58e5f4aa368f148e987c/notes/handoff/dots-cycle-673.md)
- 命題は `∀ (a : Ast) (rows : Positions a → Common.Row)` を量化する。`Positions a` は `Fin a.rowDeclarations.length`。右辺は `run a` に含まれるスキームと任意の行パラメータを存在量化し、具体化の全位置での等号を取る。行は `Nat × List Int → Prop` で、台の有限性も、可解性も、成功した解決も仮定しない。`lower` の失敗枝では両辺が偽となる。成功枝では `generated_exact` と `solve_all_instances_exact` により両方向を閉じる。C672 の番号付き AST に対する旧対照は旧命題の範囲を示しており、旧同値の反証にはならない。 [固定命題と証明](https://github.com/momota1029/yulang/blob/f5a190b7e3dbb3933e78c30fb1e459d04ebb602d/lean/Yulang/I139DeclaredAstRelayAllRows673.lean#L308-L356)

## 独立性の欠落と名前解決の境界

1. **実行走査への依存。** `VisibleAt` は `leaf`、`enter`、`left`、`right` で定義され、`visible_exact` はリスト所属との対応を帰納法で証明する。しかし `Header` は `receivers a` と `nominals a` を、`HeadDeclared` は `families a` を使う。これらはいずれも `visibleDecls a.modules` の `filterMap`。反例として、`headerUsesExecutableTraversal` と `operationUsesExecutableTraversal` では、その呼び出しを明記した式との同値が任意の AST で `Iff.rfl` となる。基準 fixture の受け手を false の祖先下へ動かすと、その同じ走査が固定判断と実行の双方から受け手を落とす。`visible_exact` を使う後段の出典補題では、この共有を解消できない。 [宣言の走査](https://github.com/momota1029/yulang/blob/f5a190b7e3dbb3933e78c30fb1e459d04ebb602d/lean/Yulang/I139DeclaredAstRelayAllRows673.lean#L75-L127) · [固定判断](https://github.com/momota1029/yulang/blob/f5a190b7e3dbb3933e78c30fb1e459d04ebb602d/lean/Yulang/I139DeclaredAstRelayAllRows673.lean#L220-L320) · [出典補題](https://github.com/momota1029/yulang/blob/f5a190b7e3dbb3933e78c30fb1e459d04ebb602d/lean/Yulang/I139DeclaredAstRelayAllRows673.lean#L374-L469) · [Probes.lean](Probes.lean)
2. **family の同一性の出典。** `Body.perform` と `FamilyDecl.symbol` は同じ `Nat` を照合し、選ばれた family の数をそのまま `(symbol, [])` にする。周報付属の設計では数値を記名トークンと位置づけている。定理には元の綴りや修飾 path とトークンの対応がない。対照では `left` と `right` の各 module に可視の `coin` を置く。族トークンがともに 17 だと拒否され、17 と 18 にすると、呼び出しに 17 と 18 のどちらを置くかだけで選ばれる族と必須 head が変わる。これは名前解決済みの番号と、名前の字句的な intern 値を Lean の入力から区別できない例である。receiver 名・nominal 名・field 名は文字列で、行端点は binder 宣言順から生成されることも確認した。 [設計](https://github.com/momota1029/yulang/blob/63d69d6dad3a2e51f9fb58e5f4aa368f148e987c/notes/design/i139-c673/README.md) · [Probes.lean](Probes.lean)
3. **module 可視性の範囲。** モデルは根から宣言までのすべての module と leaf の Bool が true のときだけ列挙する。呼び出しの所属 module や参照 path は `Call` にない。対照では受け手の上の module 名を `clients` から `unrelated` に替えても `run` は定義的に等しい。また、祖先が false だと、その枝の内側から参照する場合も AST 上で区別できない。仕様 §2.3 は子から親の `my` が見え、親から子の `my` は見えないと定め、`::` の経路も持つ。§2.4 の `use`・別名・再公開・衝突規則も、Bool の積だけからは導けない。呼び出し位置に相対的な可視性を既に与えた木の近似として読む範囲で動作する。 [spec §2.2–2.4](../../../spec/02-declarations.md#L110-L205) · [Probes.lean](Probes.lean)
4. **同じ字句 scope の再束縛。** `sameScopeRebindingRejects` は同じ module に、実戻り行を空に縛る古い `accept` と、`'upper` を取る新しい `accept` をこの順に置く。後者だけなら基準の割当てが成立する。両方を可視とすると C673 は一律に拒否する。§2.1 の同じ scope の `my` は後の束縛で前を隠せる。旧束縛の Bool を外部で false にできるものの、C673 には `my` の区別や後勝ちの判断はない。行 binder リストは別に `Nodup` を要求し、未参照の名前の重複も拒否する。これは単一の明示宣言 scope への制限であり、`my` の規則を行 binder に適用する根拠にはならない。 [spec §2.1](../../../spec/02-declarations.md#L7-L37) · [Probes.lean](Probes.lean)

## 行規則と対照

| 規則 | 確認結果 |
| --- | --- |
| 共変の向き | 名目の一致と宣言内の単相 `run` の骨格を照合し、実戻り行 ⊆ 期待戻り行を要求する。基準では実側が `{flip}`、期待側が `{flip, 18}`。真包含を受理し、反転した割当ては宣言側・具体化側ともに拒否。 [spec §4.4・§4.6](../../../spec/04-types.md#L121-L156) · [nominal と field の量化](../../../spec/04-types.md#L212-L236) · [spec §6.5](../../../spec/06-roles.md#L393-L409) |
| 共有 binder と順序 | 同じ宣言名を実側と期待側で参照すると同一位置になり、必要な `flip` だけが残る。先頭二宣言の交換は同じ宣言名への置換であり、任意の割当てで両側の具体化を移送できる。元の 3 宣言に 4 番目の位置はない。 [spec §10.24](../../../spec/10-inference-core.md#L844-L854) · [spec §10.26.2–3](../../../spec/10-inference-core.md#L882-L911) |
| 明示空上限と開いた行 | `.empty` は実戻り行にだけ空上限を課す。`coin()` は矛盾し、純粋なリテラルは任意の未使用行と両立する。基準の未使用 binder は全 occurrence を含む無限台の具体化も持つ。これは I-138 が指定した局所的な境界についての結果。§5.5b の一般化直前・SCC での検査や、一般化後には注釈を再検査しない規則を表す構文はない。 [spec §5.5・§5.5b](../../../spec/05-effects.md#L117-L154) · [spec §10.24](../../../spec/10-inference-core.md#L844-L854) |
| operation の族 | 可視の族・operation 宣言と対象署名の照合が必要。名前だけを未宣言にする、族を隠す、operation を隠す、署名を替えると拒否する。可視の `coin` と不可視の同名 `coin` が共存しても結果は同じ。同一族の別 operation に替えても同じ head を要求する。 [spec §5.1](../../../spec/05-effects.md#L8-L30) |
| 受け手、field、binder の AST 改変 | 未宣言の受け手名、同名可視 field の追加、別 formal、実側または期待側の未宣言 binder を拒否する。別名 field の追加では同じ field が選ばれ、全割当ての解集合が一致する。不可視の同名 field または無関係な受け手宣言の追加では返却スキーム列が同じ。 [I-139 §4](../../plan/dots-inbox.md#L1751-L1756) · [Fixtures.lean](Fixtures.lean) · [Probes.lean](Probes.lean) |

## ユーザー判断が必要な点

- **同じ名目型の同名 field。** 例えば `Relay 'e` の `struct self` に `run: () -> ['e] bool` を二つ宣言したとき、型宣言を常にエラーにするか、参照時に可視候補が複数のときだけ曖昧とするか。I-139 §1・§4 はこの断片で一意の可視 field を要求している。仕様 §4.4・§4.6 は名前付き field と nominal の宣言を定めるが、この重複の規則は定めていない。§4.3 の構造 record には先勝ちがあり、これを nominal の宣言に広げるかも別の判断になる。監査としては I-139 の拒否を断片内の規則として保持し、言語仕様への昇格は判断を待つ案を推す。 [I-139](../../plan/dots-inbox.md#L1748-L1755) · [spec §4.3–4.4](../../../spec/04-types.md#L83-L156) · [spec §4.6](../../../spec/04-types.md#L212-L236)
- **族トークンの信頼境界。** 例えば `left::flip::coin()` と `right::flip::coin()` の宣言が両方見える場合、次の AST で元の module path と族名を照合するか、名前の符号化までを信頼入力とするか。元の名前と修飾 path を入力に残し、族の同一性を導く案を推す。符号化を使う場合は綴り・path の保存と、同名の別宣言をどう区別するかを明示する必要がある。 [spec §2.3–2.4](../../../spec/02-declarations.md#L136-L205) · [spec §5.1](../../../spec/05-effects.md#L8-L30)

## 再現

監査 clone の根から実行する。別 worktree は公開先端を指す。

```bash
git worktree add --detach ../yulang-c673-audit-2026-12-07-dots 63d69d6dad3a2e51f9fb58e5f4aa368f148e987c
bash notes/design/supervisor-audit-2026-12-07-c673/replay.sh ../yulang-c673-audit-2026-12-07-dots
```

公開 `replay.py` の記録と同じ `--equivalent-lean-tree` を指定した。保持 pin `5000431825d0f1bb0aac32d4f765054f8a57eaa2` と監督側の親の `lean` subtree はともに `2f04d99a36301dc5135cb54c0d37ccefd314a414`。公開スクリプトは推移 import 43 本、固定 module、独立した `Audit.I139C673` と旧 C672 対照を再構築した。設定は `-j 1 --trust=0 -DwarningAsError=true`。公開の `replay.txt` と `diff -u` で一致した。公開監査の新 module 50 件と consumer 6 件は許容公理の部分集合だけに依存する。`all_rows` 自体は許容 3 公理すべてに依存する。 [公開リプレイ](https://github.com/momota1029/yulang/blob/63d69d6dad3a2e51f9fb58e5f4aa368f148e987c/notes/design/i139-c673/replay.txt)

未ビルドの dot worktree で `elan run leanprover/lean4:v4.35.0 lake -d lean build --wfail +Yulang.I139DeclaredAstRelayAllRows673:olean` を実行し、45 jobs で成功した。公開リプレイに記録された 43 本の blob は dot worktree と照合した。Matrix は厳格設定で不一致 0、受理 10、拒否 1,014。公開の `matrix.txt` と一致した。独自の fixture と probe も同じ厳格設定で検査し、`#print axioms` で許容公理の部分集合だけを確認した。 [replay.sh](replay.sh) · [Fixtures.lean](Fixtures.lean) · [Probes.lean](Probes.lean)

集約 Audit と全 Lake ターゲット、Rust パーサーとの対応、元の surface 構文からの elaboration、言語全体の主型・健全性は検査対象外。C673 周報は I-134 のバイト、字句、owner、CST の次作業を取り下げ、型の局所断片を報告して終了している。 [C673 周報](https://github.com/momota1029/yulang/blob/63d69d6dad3a2e51f9fb58e5f4aa368f148e987c/notes/handoff/dots-cycle-673.md#L11-L25)
