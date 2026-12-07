# C674 の I-140 定理の独立監査（2026-12-07）

`Dots.I140.C674.ScopedNamedPathAllRowsI140C674` は、固定された AST と `meaning` に対して両方向が成立する。C673 で実行側と共有していた可視宣言の走査は、C674 の宣言的判断から除かれている。I-140 への適合は **Partial**。field の可視性を入力の `Bool` で与えており、名前指定の `use` の衝突が再公開や外からの参照で見落とされる。 [I-138](../../plan/dots-inbox.md#L1728-L1740) · [I-139](../../plan/dots-inbox.md#L1742-L1758) · [I-140](../../plan/dots-inbox.md#L1760-L1771) · [常設指示](../../plan/dots-standing-orders.md#L74) · [C673 の独立監査](../supervisor-audit-2026-12-07-c673/README.md)

## 判定

| 項目 | 判定 | 証拠 |
| --- | --- | --- |
| 1. 固定 | Pass | C672 と C673 の固定 blob が一致。C673 終了後の既存 Lean ファイルへの変更は集約 import と README への追記のみ。C674 の固定から公開先端まで Lean に差分なし。 |
| 2. 入力と持ち込み | Partial | 量化は AST と元 binder 上の行割当て。数値 ID、候補、勝者、制約、解は入力にない。族の番号は解決した宣言の修飾名由来。旧 `FieldDecl.visible : Bool` は残る。 |
| 3. 宣言的判断の独立性 | Pass | `Reach`、宣言位置、可視性、最も近い名前、後勝ちが独立。補助定義と帰納関係の構成子まで辿って、実行側の走査・候補リスト・`visibleDecls` への依存がないことを確認。公開対照と独自改変の両方で固定 AST 上の不一致を証明。 |
| 4. 仕様との対応 | Partial | `my` の後勝ち、兄弟の修飾 path、不可視の子の拒否、名目宣言の同一性、単相 operation の族の補完を確認。明示 import の衝突が再公開や外からの参照で消える。修飾 path の探索優先順位など、仕様で決まらない規則が残る。 |
| 5. 両方向と AST 対照 | Pass | 兄弟の別宣言・別 head、不可視・改名による全割当ての拒否、後勝ちと順序交換を独自 AST で確認。別名と直接参照からは同じ宣言・全割当てを得る。 |
| 6. 厳格ビルドと公理 | Pass | Lean 4.35.0 で公開リプレイを再実行。固定定理と解決の対応補題の公理は `propext`、`Classical.choice`、`Quot.sound` のみ。独自の検査も厳格設定で通過。 |
| 7. 周報の範囲 | Partial | 周報は一 band・一呼び出しの断片と検証範囲を明記し、バイト列・parser の作業を再開していない。I-140 の終了条件を満たしたという結びには、field の入力制約と衝突の反例が反映されていない。 |

## 固定と量化

- 監督側の親は `d94aabbd11bebc24bc84df49ee577bd0ab92e119`。`timeout 60` 付きの origin fetch は成功した。`work/dots-main` の取得時先端は `e633384de1402adf38fa5047a0b60e3945891f62`。dot の detached worktree は固定・証明コミット `189e3fc97f6ddbb384de6aa8e457ec3df9b03791` に置いた。定理ファイルの blob は固定時と先端のどちらも `89415aedb6584cc51a36fbfda32c1cfb5347100d`。 [C674 周報](https://github.com/momota1029/yulang/blob/e633384de1402adf38fa5047a0b60e3945891f62/notes/handoff/dots-cycle-674.md)
- C672 の固定ファイルは固定時と C674 先端ともに `fadf966ce165d11445ef07686d5271ad865377e2`、C673 は `7b8a75346d579e14df6c814d49800b5b7da0c081`。C673 終了 `63d69d6da` から C674 先端までの各コミットについて `lean/` のパスを調べた。従来の定理・証明・依存ファイルの編集はなかった。C672・C673 の設計ディレクトリにも差分はなかった。
- `∀ (a : Ast) (rows : Positions a → Common.Row)` の `Positions a` は、書かれた行 binder の列の `Fin a.rowDeclarations.length`。各参照は binder 名から位置を得る。右辺では返却スキームと `Positions a → Common.Row` のパラメータを存在量化し、元の全位置で割当てが等しいことを要求する。行は `Occurrence → Prop`。解決成功・可解性・有限台の前提はない。`lower_exact` が失敗枝と成功枝を覆い、成功枝では `generated_exact` と `solve_all_instances_exact` を使う。 [固定命題と証明](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/lean/Yulang/I140WrittenPathAllRows674.lean#L185-L275)

## 独立性と入力

- `meaning` は `Declares`、`UpperHolds`、`EffectHolds` を使う。`Declares` は binder 名の重複排除、`Header`、`Binds`、`UpperDeclared`、`HeadDeclared` を要求する。`Binds` は原 binder 列の位置と綴りに対する `UniqueHit`。`Header` は受け手と二つの名目型参照に `Resolves` を使い、同一 `Located` 上の名目宣言の field を `UniqueHit` で選ぶ。`HeadDeclared` は `Resolves` と operation の `UniqueHit` を使い、署名と access を確かめる。`UniqueHit` は対象リストの構成に沿った帰納関係で、同じ内容の二つの出現も区別する。`UpperHolds` は `rowLe` と `rowEmpty`、`EffectHolds` は行の要素関係に還元される。 [判断の定義](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/lean/Yulang/I140WrittenPathAllRows674.lean#L33-L121)
- `Resolves` の `Reach` は、各段で書かれた子の一意な出現と `Sees` を要求する。`BindingAt` と `ImportAt` は書かれた entry の添字を使い、`SelectedDirect` は一意の出現か、通常の `my` だけが競合するときの最大添字を選ぶ。`AtName` は直接宣言との衝突を調べ、別名は import 元の位置から対象の直接宣言を引く。`Occupied` は可視の宣言または import の存在であり、`Resolves` はそれを使ってより近い候補 scope が空であることを求める。`Prefix`、`Sees`、`SeesImport` は path と書かれた可視性種別の関係。実行側のリストとの対応は `follow_exact`、`resolve_exact`、`bind_exact` および field・operation の補題で証明する。`List.finRange` と元の構文リストは共有している。 [解決の定義](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/lean/Yulang/I140NamedScopeResolve674.lean#L79-L216) · [依存の検査](Dependencies.lean)
- `Located.ordinal` と `Fin` の添字は書かれた列に由来し、`Access` は宣言の可視性種別を記録する。`familyHead` は解決された `origin ++ [familyName]` を `pathDigits` と `packDigits` で符号化する。`familyHead_path_exact` はこの完全修飾名の等号と head の等号を同値にする。別名の綴りは最終的な `Located` を変えない。 [族の同一性](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/lean/Yulang/I140FamilyNameIdentity674.lean#L85-L114) · [別名対照](Probes.lean)
- 公開対照は同じ AST と同じ割当てのまま `runWith` にだけ `dropCaller` を渡す。宣言的判断が成立し、実行結果は空になるので、置換後の iff はその割当てで偽となる。独自対照は所属 module を保ち、実行側の修飾 `left::flip` だけを存在しない module に向ける。同じ行割当てに対して `meaning` が成立し、実行結果は空となり、改変 resolver は `LookupExact` を満たせない。元の両命題を明示的に展開して反射律で閉じようとする対照と、推移依存の検査も置いた。 [公開対照](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/lean/Audit/I140C674.lean#L130-L135) · [独自対照](Probes.lean) · [依存の検査](Dependencies.lean)

## 仕様との差と反例

1. **field の可視性を与える入力。** `FieldDecl.visible : Bool` は宣言のアクセシビリティ修飾子や呼び出し位置から導かれない。`fieldBooleanChangesAnswer` は同じ名前・同じ型の `run` を二つ置き、二つ目の `visible` だけを反転させる。`true` なら両側が任意の割当てを拒否し、`false` なら最初の `run` が選ばれて具体化を返す。この差は field の書かれた名前や型から導けない。§4.4・§4.6 は record／`struct self` の field と名目型の形を定め、I-140 は参照時の可視一意性を求める。どの構文事実から可視性を導くかが残る。 [spec §4.4](../../../spec/04-types.md#L121-L158) · [spec §4.6](../../../spec/04-types.md#L212-L234) · [反例](Probes.lean)
2. **再公開が import 先の衝突を見落とす。** `source` に `act flip` と `our use right::flip as flip` を置き、`bridge` に `our use source::flip as renamed` を置く。`source::flip::coin()` は全割当てで拒否される一方、`bridge::renamed::coin()` は `source` の直接宣言を選び、その族を含む具体化を返す。`AtName` の import 枝は対象に `SelectedDirect` だけを要求し、対象の import 衝突を検査する `AtName` を使わない。実行側も対象で `chooseDirect` だけを呼ぶ。§2.4 は名前指定の `use` と自分の定義が衝突すればエラーと定めている。参照先に直接宣言があり、その宣言を一段の import で選ぶ例である。 [spec §2.4](../../../spec/02-declarations.md#L193-L214) · [反例](Probes.lean)

3. **呼び出し位置で import と自分の定義の衝突が消える。** `clients` に `my accept` と `our use provider::accept as accept` を同居させる。内側の `accept` は全割当てで拒否する。外から `clients::accept` を使うと、`BindingAt` と `directs` が `my accept` を先に除外するため、再公開された受け手を使って具体化を返す。対象 module の宣言が衝突するかどうかまで、参照した側の可視性で変わる。 [spec §2.4](../../../spec/02-declarations.md#L193-L214) · [反例](Probes.lean)

§2.1 の同じ scope の `my` 後勝ちは、二つ目の `accept` の選出と、二つ目だけを残した場合の解集合の等しさで確認した。順序を交換すると空の上限が選ばれ、operation の effect を含められなくなる。同じ module の同名 `our`／`pub` は、今回の参照時判定で拒否される。仕様の「エラー」に対して検査を参照まで遅らせた形で、重複名を参照しない module の全体検査は定理の外にある。 [spec §2.1](../../../spec/02-declarations.md#L23-L37) · [独自 fixture](Fixtures.lean)

§4.4・§4.6 の名目性について、受け手の期待型と実引数は同じ宣言位置を指す必要があり、同じ綴りだけでは通らない。選ぶ単相 field の戻り行は名目型が宣言した formal に結び付く。struct 全体の構築や型 alias の展開は定理の範囲外。§5.1 の型引数・追加 effect のない `our`／`pub` operation について、書かれた署名と所属族を照合し、元の行にその族を要求する。不可視の module は修飾しても拒否される。 [spec §2.3](../../../spec/02-declarations.md#L136-L174) · [spec §4.4](../../../spec/04-types.md#L121-L158) · [spec §4.6](../../../spec/04-types.md#L212-L234) · [spec §5.1](../../../spec/05-effects.md#L8-L35) · [独自 fixture](Fixtures.lean)

## ユーザーに確認する意味論

- **最も近い名前の対象。** §2.1 は同一 scope の `my` の順序を、§2.3 は子から親の `my` が見えることを定めている。修飾 path の先頭を確定してから辿るか、末尾名まで見つからなければ外側の同名 module も探すかは明記されていない。`clients` と根に `left` を置き、根の `left` にだけ `flip` を置くと、C674 は `clients` の `left` に到達できても根の `left::flip` に戻る。逆に手前の末尾名が衝突や解決不能の import で占有されていると探索を止める。修飾子の先頭を字句的に確定する案を推す。そうすると、近くの `left` を明示的に選んだ後の誤記が遠くの宣言へつながりにくい。 [spec §2.1・§2.3](../../../spec/02-declarations.md) · [修飾 path の対照](Probes.lean)
- **名前空間と異なる宣言種別。** `Decl.name` は受け手・型・族を一つの名前で比較し、解決後にだけ求める種別を確認する。例えば子に値 `my Packet ...`、親に `struct Packet ...` があると、型位置の `Packet` も子の値に遮られる。型位置・値位置・族への path を別々に探すか、どの組合せが名前を共有するかを確認したい。型位置と値位置から設計を明示する案を推す。 `any` の型と値はすでに名前空間を区別している。同じ module の `my accept` と `our accept`、同じ別名を持つ明示 import 二つについても、どの衝突を許すかを確認したい。 [spec §4.1](../../../spec/04-types.md#L24)
- **明示 import の path と可視範囲。** C674 は `use left::flip as renamed` の先頭を band 根から探す。普通の `left::flip` と同じ相対探索にするか、明示された根からの import を設けるかを確認したい。`mod clients` 内の `left` と根の `left` が異なる場合、同じ表記には同じ探索規則を使う案を推す。普通の private `use` を子 module が継承するか、`my` の名前を `our use` で再公開できるか、`our use flip::coin as toss` の operation への直接別名をどう表すかも確認点。§2.4 の「その module の中だけ」を子へ広げるか明示すると、通常の `my` の継承と比較できる。非公開の `mod inner` を宣言した親から `inner::member` に到達できるかも、子 module の可視性を決めるときに確認したい。C674 の `.localOnly` の module は、その module と子孫からだけ辿れる。 [spec §2.2–2.4](../../../spec/02-declarations.md#L110-L219)
- **field の可視性の出典。** 例えば `struct Packet 'e { run: () -> ['e] bool }` の `run` が常に見えるか、名目型の内外で異なるかを確認したい。field 用の修飾子がない断片では名目宣言の可視性から導き、field に独自の可視性が必要なら対応する構文事実を定める案を推す。 [spec §4.4](../../../spec/04-types.md#L121-L158) · [spec §4.6](../../../spec/04-types.md#L212-L234)

- **離れた受け手と行 binder。** 今回の AST は行 binder の列を呼び出しと受け手で一つにしており、別 module から選んだ受け手でも `UpperDeclared` はこの列で注釈名を探す。別の宣言で同じ `'e` を書いたとき、実際の elaboration がどの元 binder に結び付けるかはこのモデルから出ない。別 scope を扱うときは、宣言ごとの binder の由来を残し、呼び出しでの具体化によって共有を表す案を推す。 [spec §4.2](../../../spec/04-types.md#L37-L59) · [I-138 §4](../../plan/dots-inbox.md#L1735-L1737)

`our use source::via as renamed` がさらに別の `use` を指す場合は、両側で拒否される。これは周報が明記した一段 import の境界である。どこまで再公開を辿るか、循環を検査する位置は、二段目を扱うときの確認事項に残る。 [C674 の範囲](https://github.com/momota1029/yulang/blob/e633384de1402adf38fa5047a0b60e3945891f62/notes/handoff/dots-cycle-674.md#L25-L29) · [二段の対照](Probes.lean)

## 再現

監査 clone の根から実行する。

```bash
git worktree add --detach ../yulang-c674-audit-2026-12-07-dots 189e3fc97f6ddbb384de6aa8e457ec3df9b03791
bash notes/design/supervisor-audit-2026-12-07-c674/replay.sh ../yulang-c674-audit-2026-12-07-dots
```

公開リプレイは統合の推移依存 43 本、固定 C673、C674 の 5 ファイルを Lean 4.35.0 で新規構築した。監督側の親と公開ログの保持 pin `5000431825d0f1bb0aac32d4f765054f8a57eaa2` の `lean` tree はともに `2f04d99a36301dc5135cb54c0d37ccefd314a414`。再生ログは公開 `replay.txt` と `diff -u` で一致し、使用ファイルの blob は固定コミットと worktree の両方に一致した。C673 の 50 件と C674 の 22 件の `#print axioms` は許容公理の部分集合のみ。`all_rows` と `resolve_exact` は許容 3 公理すべてに依存する。 [公開リプレイ](https://github.com/momota1029/yulang/blob/189e3fc97f6ddbb384de6aa8e457ec3df9b03791/notes/design/i140-c674/replay.txt) · [監査リプレイ](replay.sh)

dot worktree の `lake build --wfail +Yulang.I140FamilyNameIdentity674:olean` は 49 jobs で成功した。公開リプレイと独自の [Fixtures.lean](Fixtures.lean)、[Probes.lean](Probes.lean)、[Dependencies.lean](Dependencies.lean) は `-j 1 --trust=0 -DwarningAsError=true` で検査した。独自の公理出力も許容公理の部分集合のみ。集約 Audit、全 Lake ターゲット、Rust パーサーと AST の対応、Yulang2 実機、言語一般の型健全性・主型性は未検証。
