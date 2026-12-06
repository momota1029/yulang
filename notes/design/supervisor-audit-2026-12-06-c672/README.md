# C672 の I-138 定理の独立監査（2026-12-06）

`ScopedAstRelayAllRowsI138C672` の両方向は、C672 の `Ast n` に対して成立する。厳格ビルド、公開ログの一致、独立対照を確認した。I-138 への適合は **Partial** と判定する。行の同値は確認できる一方、入力は平坦な宣言表と番号付き参照であり、元のモジュール木・受け手署名・字句 binder からこの表現に至る対応が残る。C672 周報の I-134 節には、終了対象の字句作業が次の予定として残っている。 [I-138](../../../notes/plan/dots-inbox.md#L1728-L1740) · [常設指示の追加](../../../notes/plan/dots-standing-orders.md#L74) · [固定命題](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L147-L181)

## 判定

| 項目 | 判定 | 証拠 |
| --- | --- | --- |
| 1. 固定 | Pass | 固定と証明・公開は同一のコミット。周報を加えた先端でも Lean ファイルは同じ blob。C672 の各コミットで、周開始前からあるファイルへの変更は心拍のみ。 |
| 2. 入力と持ち込み | Partial | 候補列・勝者・K2・解・辞書・制約・成功仮定の持ち込みなし。反面、宣言を含むモジュール木の代わりに平坦な表を用い、受け手の対応と行位置は入力の番号で表す。 |
| 3. 宣言的判断の独立性 | Pass | `meaning` の依存は `shape`、`hasOperation`、族の occurrence、行の所属・包含。宣言照合に構文データの等号と可視性を使う。 |
| 4. I-138 と仕様 | Partial | 指定された五つの行規則は表現された断片で成立する。全 `Fin n` の等号を示すが、その位置と原 AST の binder 宣言の対応は未検証。T3 の一般化直前の検査もモデル外。 |
| 5. 両方向と独立対照 | Pass | 真部分集合、純粋期待・未宣言の拒否、純粋本体、任意の未使用行、無関係な宣言追加を確認。逆向きの拒否、同一 binder、同一族の複数 operation、不可視・異なる署名も確認。 |
| 6. 厳格ビルドと公理 | Pass | Lean 4.35.0。公開元の出力は `diff -u` で完全一致。固定定理・監査の主要宣言には `propext`、`Classical.choice`、`Quot.sound` のみ。 |
| 7. 周報の範囲と方針 | Partial | 型定理の範囲の自己申告は Pass。I-134 に字句状態・実 owner の接続を次の作業として残している点は Fail。 |

## リビジョンと証明

- 監督側の親は `5c20b5c6b63c25d73d628cbeb1a9f3c309bdf29f`。監査のための clone はこのコミットで開始した。
- 固定・証明・公開は `3154f6ee55dd7b19733d73aa448cf1226579e815`。親は `94b690ee2af5f4aa48108b6556576bace73fc149`。このコミットで `lean/Yulang/I138AstRelayAllRows672.lean` と公開リプレイを新設した。独立した後日の証明コミットはない。
- 周報は `e9940f81c880e48d226fb3957e25d2417da6450a`。固定から周報までの変更は周報の新設と心拍の更新。Lean ファイルの blob は両方で `fadf966ce165d11445ef07686d5271ad865377e2`。
- 周開始 `231a026a4` から周報まで、各コミットで追加以外の変更を調べた。心拍のほかに現れる `notes/design/i134-c672/marked-provider.md` は同じ周の `5c3db463d` で新設され、その後 `1bbe699b2` で編集された文書。周開始以前の固定ファイルへの変更は見つからなかった。 [固定時の差分](https://github.com/momota1029/yulang/commit/3154f6ee55dd7b19733d73aa448cf1226579e815) · [周報コミット](https://github.com/momota1029/yulang/commit/e9940f81c880e48d226fb3957e25d2417da6450a)

量化は `∀ n (a : Ast n) (rows : Fin n → Common.Row)`。右辺は実際の `run a` の返却リストにあるスキームと、自由な `Fin n → Common.Row` を存在量化し、`scheme.instantiate parameters = rows` を要求する。束縛位置の部分射影や残余の充足条件はない。有限なのは位置数と生成する辺・head の数。行は `Nat × List Int → Prop` なので、台の有限性を要求しない。 [命題](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L147-L153) · [行の定義](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/Common.lean#L21-L34)

`meaning` は `shape` で受け手・名目型・field の番号を照合し、可視の一致宣言の一意性を要求する。`hasOperation` も、可視の族・operation の一致と署名のタグから定義される。両者の `decide` はこれらの構文上の等号を判定する。宣言的側から `shapeCheck`、`operationCheck`、`generatedFlow`、`compile`、`run`、solver への呼び出しはない。証明側で `shape_exact`、`operation_exact`、`generated_flow_exact` を使って対応を立て、成功枝で `solve_all_instances_exact` を適用する。左から右は元の割当てをパラメータにして回収し、右から左は返却スキームの任意の具体化をモデルとして読み戻す。拒否枝は宣言的な形または operation が成立しない。空上限へ必須 head が届く場合は solver が空リストを返す。 [宣言照合と意味](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L54-L128) · [生成と証明](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L130-L181) · [solver の両方向](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/CommonRowHeadSolver.lean#L24-L57)

## 仕様との照合

| 規則 | 確認結果 |
| --- | --- |
| 共変の向き | `meaning` の `rowLe (rows actual) (rows expected)` に対し、生成は `.flow actual expected`。既知の期待型を持つ境界で field と関数の戻り位置を共変に辿る向きと合う。実行側はこの境界の行だけを扱う。 [spec §4.4・§4.6](../../../spec/04-types.md) · [spec §6.5](../../../spec/06-roles.md#L393-L409) |
| 同じ行変数の共有 | 同じ `Fin n` を参照すれば同一の行。自己辺の対照では `flip` の要求だけが残る。宣言から同じ位置を割り当てる対応は別途必要。 [spec §10.24](../../../spec/10-inference-core.md#L844-L853) · [spec §10.26.3](../../../spec/10-inference-core.md#L901-L911) |
| 明示空上限 | `.empty` は `rowLe (rows actual) rowEmpty` と `.pure actual` に対応する。必須の族があれば拒否し、純粋な本体では実戻り行を空にした解がある。 [I-138](../../../notes/plan/dots-inbox.md#L1728-L1740) · [spec §10.24](../../../spec/10-inference-core.md#L844-L853) |
| 未拘束行 | 純粋な本体と変数上限の組合せでも、実戻り行を `{flip}` にできる。未使用位置には、任意の族番号に対する `(family, [-1])` をすべて含む行を代入できる。省略や `[_]` の構文と、一般化直前に見えた具体 effect を調べる T3 の時点は表現されない。`.empty` の検証は I-138 の明示上限に限る。 [spec §5.5・§5.5b](../../../spec/05-effects.md#L117-L152) · [spec §10.24](../../../spec/10-inference-core.md#L844-L853) |
| 呼び出しと族 | `(family, operation)` で一意の可視宣言を探し、`.monoUnitBool` を確認したうえで `(family, [])` を要求。呼ばない operation を追加しても head は増えない。その族の別 operation が存在しても、呼んだものが未宣言・不可視・対象外署名なら拒否。 [spec §5.1](../../../spec/05-effects.md#L8-L35) |
| 全解と値型の範囲 | 行の割当てとスキーム具体化の等号は確認した。I-138 の後段や §10.26 が区別する、値型と行を同時に解く型付け・主型・統合の義務はこの命題の範囲外。 [spec §10.26](../../../spec/10-inference-core.md#L874-L917) |

## 欠落と具体的な対照

1. **受け手の署名と対象宣言の照合が番号に縮約されている。** `receiverNumbersOnly` では、宣言表を固定し、`knownReceiver` と `signatureReceiver` をともに `100` から `777` に変えても、同じスキーム列を得る。片方だけを変えると拒否される。署名宣言の欄がないため、たとえば `777` の署名が存在しない環境と、それが存在する環境は AST で区別できない。`sameNominalDifferentFieldPasses` では、名目番号 `42` に可視 field `8` の行を追加しても、field `6` の一致一件だけで通る。単一 field の検査を名目型宣言全体に対して行う、という解釈への反例である。非再帰・単相・一つの行 formal の形は `Decl` の規約で固定されている。 [AST と形の定義](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L19-L83) · [Probes.lean](Probes.lean)
2. **全位置の等号と、元の binder 位置との対応の間に段差がある。** `extraSlotIsFree` では、宣言表と参照先 `0,1` を保ったまま、入力を `Ast 3` から `Ast 4` に組み替える。新しい位置 `3` に任意の行を割り当てても同値は成立する。字句 binder の宣言列が AST にないので、位置数の増加と元の宣言の増加を結び付ける条件がない。逆に、同一参照が同一位置を使う場合の共有は `sharedBinderInstances` で確認できる。省略/`[_]` の注釈も入力形にないため、純粋な `run` の未拘束行が、注釈を省いた原 AST から同じ形へ残る経路は検証できない。以上二点は固定命題の論理的反例ではなく、I-138 の原 AST に関する主張へ拡張する際の境界である。 [量化と AST](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean#L34-L52) · [Probes.lean](Probes.lean)
3. **I-134 節の予定が I-138 と衝突する。** C672 は「次は原本の字句状態と実 owner の境界を接続する」と記す。具体的に参照しているのは、三重引用符で囲まれた文字列中の `my trigger () = flip::coin()` を旧モデルが実束縛として拾う対照。この履歴上の反例は旧モデルの限界を示す。そこから字句状態と owner の接続を次の型定理の作業にする計画は、AST を信頼境界として I-134 を立て直す I-138 と衝突する。周報の冒頭と末尾は AST への切り替えと次の inbox 待ちを明記している。 [C672 周報](https://github.com/momota1029/yulang/blob/e9940f81c880e48d226fb3957e25d2417da6450a/notes/handoff/dots-cycle-672.md) · [旧対照の原本](https://github.com/momota1029/yulang/blob/94b690ee2af5f4aa48108b6556576bace73fc149/notes/design/i134-c672/fixtures/relay-quoted-opaque.yu) · [I-138](../../../notes/plan/dots-inbox.md#L1728-L1740)

周報の I-138 節は「完全な型推論や AST 変換の主張ではなく、この一件の範囲に限る」と明記しており、言語全体の推論健全性や主型性の完成は主張していない。元の字句 binder と言える範囲は、上記のとおり C672 の入力に既に与えられた位置に限る。 [C672 周報](https://github.com/momota1029/yulang/blob/e9940f81c880e48d226fb3957e25d2417da6450a/notes/handoff/dots-cycle-672.md)

## 再現

固定コミットの detached worktree を一つ用意し、監査 clone から実行する。

```bash
git worktree add --detach ../yulang-c672-audit-2026-12-06-dots 3154f6ee55dd7b19733d73aa448cf1226579e815
bash notes/design/supervisor-audit-2026-12-06-c672/replay.sh ../yulang-c672-audit-2026-12-06-dots
```

`timeout 60` 付きで origin から両ブランチを取得した。取得に成功したため watch ref は使わなかった。固定側の未ビルドの checkout で `elan run leanprover/lean4:v4.35.0 lake -d lean build +Yulang.I138AstRelayAllRows672:olean` を実行し成功した。リポジトリ内の推移 import 43 本のソースを、公開リプレイの依存 pin `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、固定コミット、監督側の親の間で比較し、差分がないことを確認した。

`replay.sh` は固定版の公開スクリプトを再実行して `replay.txt` を `diff -u` で照合し、続いて独自ファイルを `-j 1 --trust=0 -DwarningAsError=true` で検査する。固定ファイル・推移 import・独自ファイルについて `sorry`、`admit`、`native_decide` の使用をソースから確認した。該当したのは依存の英文 docstring にある通常語の `admit` 一件だけ。出力に `sorryAx` はない。 [Fixtures.lean](Fixtures.lean) · [Probes.lean](Probes.lean) · [リプレイ出力](replay.txt)

全 Lake ターゲット、Rust パーサー、元 AST から C672 への変換、旧バイトモデルの再実行は監査範囲外。固定版の定義と証明は監査用の比較対象として読み取った。
