# C696–C697 独立監査 — I-145 と高階 handler の残余行

監査日 2026-12-08。監督指示は `integration/m1-final` の `83c02d802f818053d738329b3ae1ceca16c44d93`。GitHub から新規 clone し、その SHA を監査の親とした。検証用の detached worktree は同時に取得した `work/dots-main` の先端 `7b91faa537e6d851f2e7e62a7c77a14d87997d69`。対象は C696 と C697。owner の案 A は、構文で判定できる断片を閉じ、外は保留し、表面型言語と公開 scheme の構文を維持するという決定である。 [I-144](../../plan/dots-inbox.md#L1814-L1836) · [I-145][i145] · [C694 独立監査](../supervisor-audit-2026-12-08-c694/README.md) · [C696 周報][r696] · [C697 周報][r697]

**判定。指定された effect を高階引数の行から引く関係は公開型で書ける。** C697 が反証したのは、固定 scope の名前を任意長の行に対して使う現行 `CompTerm` / 番号付き `Receipt` の表現力である。C698 の引継ぎは、外から受けた thunk を handler が呼ぶ例を `F′` 候補から外す方針を明記している。I-146 では、その例を残して、内部の行表現と公開型への意味保存の接続を先に求める。 [T2][t2] · [反証][obstruction] · [引継ぎ][next]

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. `CandidateF` の独立性 | Pass | AST、束縛位置、書かれた宣言・注釈から計算する。ground の操作 arm だけを追加検査し、family は既存の構文判定を使う。 [定義][f] · [極性と使用位置][pol] · [既存 F][oldf] |
| 2. 必須対照と境界 | Pass | `CandidateF` で 13 の確認対象が内側。C694 の積と C695 の入れ子は外側。C685/C686/C683 の境界には、式としての除外と、入力注釈で書けない条件の両方がある。下の対照表を参照。 [所属][members] · [注釈の対照][fixtures] |
| 3. 一度だけの固定と進路 | Partial | 最終固定 0 件。既存の固定と `Typing` は維持され、3 周の期限は始まっていない。形状別回復は 0 段。C697 は基本的な高階 handler を外す新しい境界を次周の候補に選んでいる。 [集計](#軌跡と範囲) · [提案された境界][gate] · [引継ぎ][next] |
| 4. 読戻しの独立性と実返却 | Partial | 検査した経路への fixture 型や solve 済み証人の注入はなかった。3 つの family 対照は実 AST からコードを生成し保留と再開に照合。batch、`echo`、`strip/strip2` は証明済みの対照で、同一の外側入口による自動読戻しは未成立。 [family][emitcontrols] · [batch][batch] · [ground][groundecho] |
| 5. 行減算の反証の範囲 | Pass | 任意の現行 receipt の族に対する反証。任意長の行を含む carrier と固定 arity の名前の解釈が前提。公開型全体の不可能性は導けない。 [対称性][swap] · [反証][obstruction] · [独立プローブ](Probes.lean) |
| 6. 厳格再演と公理 | Pass | C696 の監査 4 本・C697 の監査 10 本と独立プローブを再演。計 187 公理照会・41 guard が通り、許容外の公理なし。 [再現](#再現) |

## 公開型と行減算

公開側の表記は **明示 head と共有する残余行**。質問の `[op | 'e]` に当たる書き方は `[op, 'e]`（単一 operation の family を想定）。`|` はこの行の区切りに使わない。旧資料の `;` も現仕様では `,`。§5.2 の公開型 `'a [flip, 'b] -> ['b] list 'a` は直接の例で、T2 は高階引数についても `('a -> [undet, 'd] 'b) -> 'a -> ['d] list 'b` と明記する。head は効果の存在要求ではない。出力側の同じ tail が処理後に残る。 [T1](../../../spec/traps.md#L21-L36) · [§5.2](../../../spec/05-effects.md#L39-L59) · [T2][t2] · [§10.2](../../../spec/10-inference-core.md#L23-L36)

§10.3.1–3 では `[io, 'e]` は明示 head と保護された tail の和。`'e` 自体にも同名の保護された効果が入り得る。`'e[io]` はその出現で `io` を引けるという許可、`'e?` はその位置での保護の解除で、差集合を表す汎用演算子の綴りではない。公開型に境界 ID は出ない。処理の条件は、解決済み key が一致し、現在の保護がないこと。符号付き核では全座標で重み 0 が条件になる。family に複数の operation がある場合、一つの arm で family 全体を消せるとは限らない。 [§7.3](../../../spec/07-display.md#L68-L95) · [§10.3.1–3][math] · [§10.3.4](../../../spec/10-inference-core.md#L89-L106)

旧 effect リファレンス §Effect row は `'e` を残りの effect と定義し、旧型理論の `run_console` も同じ tail を結果に残す。directed-weight 版は上界を head と tail に分け、許可された head だけを消費する。旧仕様の `catch f()` は注釈で見せた `outer` を分離し、公開型を `(() -> [outer; gamma] value) -> [gamma] unit` としている。旧 shift/peel メモの `ε = [α | rest]` を作るなという注意は、裸の未知行を等式で分解する内部求解への注意である。ここで使うのは反変位置の**上界**。旧 hover 文書には重みを表示する後日の判断があるため、旧概要の表示方針を現仕様へ持ち込まない。 [素材一覧](../../../spec/00-sources.md#L18-L32) · [旧 effect リファレンス][oldref] · [旧型理論][oldtheory] · [旧行上界][oldweight] · [旧残余表示][oldresidual] · [旧 callback][oldcallback] · [旧公開型][oldresult] · [旧照合][oldmatch] · [旧概要][oldbrief] · [旧 hover][oldhov] · [資料の優先順位](../../../spec/10-inference-core.md#L9-L21)

### 表面例

```yulang
act stop:
    our abort: () -> ()

my run(f: () -> [stop] ()) = catch f():
    stop::abort(), _ -> ()
    v -> v
```

期待する公開型は `run : (() -> ['a, stop] ()) -> ['a] ()`（質問の `'e` を §7.4b の命名順で `'a` とした）。`[stop]` 注釈は callback 境界でこの family を handler に見せるために必要。ほかの effect は tail として伝播する。両 arm を純粋な unit にして C697 の unit のスライスと比較した。表面から C697 の AST と同じ可視性を得る elaboration の証明は別途必要になる。`catch` は shallow なので、そのまま `k ()` に替えると継続の元の行も結果に入り、この型の導出は使えない。 [表面プローブ](Callback.yu) · [可視性][visibility] · [shallow](../../../spec/05-effects.md#L71-L83) · [handler の式][shallow] · [表示順][display]

### C697 の定理が区別したもの

1. `Tail.Actual.selected` は新規の入力 AST。操作 71 の単相化を Unit に固定し、`λf. catch f() ...` に対して、任意の `r,s` で指定した矢印型が付くことと `residual([71], r) ≤ s` が同値。実際の C695 入口が返す残余と再開した plan にも同じ同値がある。C697 の読戻しはこの例では `.retained`。現在の走査では、既知 frame も矢印コードもない callee を `apply` が保留し、別途証明された `ExactCall.materialize` はまだこの走査に接続されていない。 [AST][slicer] · [型付けと実再開][slice] · [適用の判定][apply] · [残りの接続][next]
2. `H` を「key 71 で全重みが 0」の occurrence 全体とすれば、`r ∖ H ⊆ s` は `r ⊆ H ∪ s` と同値。これは共有 tail `e` を一つ具体化して `r ⊆ H ∪ e` と `e ⊆ s` を同時に満たすことに等しい。逆方向は包含の推移で、順方向には `e = r ∖ H` が証人。反変の callback 入力と共変の結果がこれらの向きを与える。固定 arity なら C697 自身の `finite_name_exact` により、そのスコープの通常の名前付き head で同じ関係を表せる。独立プローブでは保護された同名 occurrence が残ることも検査した。 [逆像と固定 arity][inverse] · [独立プローブ](Probes.lean)
3. 現行の `Common.Row` は長さが異なる重みベクトルの occurrence を含み、`residual` はその全域で capture を判定する。一方 `Receipt.Up` は名前の head を arity 1 で解釈する。arity 2 の全ゼロ `71` と `72` の交換は公開名として現在渡せる全固定 head を動かさず、自由な行・値の割当てと構造部分型付けを移送できる。したがってどの現行 receipt の上方閉包も交換で閉じる。ところが空の出力行では `71` の方だけが型付けできる。任意の receipt 族の和にも反証が及ぶ。 [型・行の解釈][receipts] · [交換と型の対照][swap] · [receipt の反証][obstruction]
4. 現仕様の符号付きモデルは各 `Fin n` の境界に重みを持つ。任意の固定 scope への量化と、同じ行内に任意長を許す Common の量化には差がある。公開の head/tail 表現があることと、現行 Common 全域でその公開型を正確に解釈したコードを自動返却できることは別の主張。後者の接続は今回未証明で、任意長の反例を結果の量化から外す根拠にはならない。 [§10.3.4](../../../spec/10-inference-core.md#L95-L112) · [§10.26.5 決定 2・5][decisions] · [反証の範囲][rowsym]

## 対照と実返却

`CandidateF` の ground 側は `F` と `scan` の連言。宣言表にある操作を調べ、局所変数があれば書かれた型の正負と de Bruijn index で追う binder の使用を見る。直接 relay では署名の両端の構文上の等しさも要求する。family 側の入力形式には操作局所変数がなく、記号的な family 中心をその代わりに扱わない。C696 の先行試作 `ProposedF` と、追加の relay 条件を持つ `Structural.CandidateF` は別の定義なので、所属判定には後者の `stated_candidates` を使った。 [構文規則][pol] · [relay][cert] · [断片][f] · [仕様との対応][fixedforms] · [所属][members]

| I-145 の対照 | `CandidateF` | 根拠 |
| --- | --- | --- |
| `echo` の `k x` と通常の継続呼出しを含む handler | 内 | `echo` が後者の具体対照も兼ねる。署名の同じ局所変数を relay。 |
| 記号的な `send` | 内 | family の宣言中心を持つ AST。 |
| `strip`、`strip2` | 両方内 | ground と条件分岐。 |
| `both`、`one` | 両方内 | 捕捉 let の高階使用と定数ラムダ。 |
| 通常 field、組の射影分岐 | 両方内 | 閉じた record と 2 本の枝で異なる射影を使う式。 |
| 同じ `id` の int/bool 利用 | 内 | 一つの let の二つの適用。 |
| C692 の `id` 持ち出し、C693 の捕捉 record ラムダ | 両方内 | family の組の各対照。 |
| `recordChoice`、callee を unit に替えた負例 | 両方内 | 前者は追加の record 分岐、後者は型の有無と所属を区別する AST 改変。 |
| C694 不変な積と入れ子の矢印、C695 の入れ子 | すべて外 | 旧 `F` 内で追加の操作 arm 条件に失敗。C694 監査の全 handler も独立に再判定。 |
| C685 の継続を返す handler | 外 | 継続の直接持ち出しを旧 `F` が除外。署名に書く内部 union の改変も外。 |
| C686 の二行、C683/C686 の required/default | 直接記述は外 | packed な右型と内部 presence 注釈を `F.annotation` が拒む。推論後の暗黙の相関まで排除する結果ではない。 |

対照の AST と所属のカーネル検査。 [旧対照][controls] · [追加対照と注釈][fixtures] · [所属][members] · [変更例](Probes.lean) · [C685–C686 の証明範囲][c687case]

C696 の `compiled_ground_internal_exact` は、任意の scope と候補内 ground 入力に対して `compileGround` が packet を実際に組み立て、その検査つき具体化の上方閉包がすべての宣言的結果と一致する。`resumeInternal` は渡された残余に対して同一モデルを証明する部品。内部 packet の `check` は `Prop` のままで、公開 scheme を計算したという主張ではない。 [内部 exactness][exact] · [残余の受け渡し][resume] · [C696 の課題][before]

- **`Emitter.Controls.*`。** `Emitter.read` の入力は AST と宣言表。`visit` は構成子ごとに降りて、名前・slot・未解決条件を組み立てる。証明中の `sendCode`、`recordCode`、`escapingCode` は `rfl` の比較先で、`fill` で選ぶ割当ては包含の証人。固定の unit 入力は、`SymbolicEntry.Input` の `SymbolicCenter.Ref` を `FixedSend.sig` として解釈する宣言形式に由来する。`readActual` は実際の再開に `.candidate` を添えるが、型付けとの全域の同値は実行時のチェックに含まれず、3 例に対して別証明される。後段には実際に走査された ledger を扱う `complete_checked_ledger` がある。元の packet と ledger を一般につなぐ定理は残っている。 [走査][emitter] · [実返却][receipts] · [3 対照][emitcontrols] · [ledger][finite] · [固定名の検査][named]
- **`Batch.exact_public_code`。** authored な非空 `List Bool` に対応する AST と同じ列からコードを作る。関数値の要求は intersection、捕捉の即時行は一つ、各結果と局所行は別 slot。`Sites` は同値の証人。実際の旧 `both` の一つの主代替にも照合するが、一般の AST 走査が `both` を読み戻した証拠ではない。 [コードと全結果][batch]
- **`GroundChecks.*`。** `one`、field、射影、二つの `id` 利用は空の宣言表と環境から `visit` と幅の条件検査を通る。期待コードは比較先。field 名を変えると試作は保留し、型なしは別証明。unit callee の改変は旧実入口で拒否し独立にも型なし。`echo` は旧実主代替と期待コード、`strip/strip2` は宣言的な全結果と期待コードを比較する。`Surface.checked` は既存構造と番号付けの検査で、§7.4b の正規文字列や全域の principal scheme の検査は含まない。別操作に替えた対照では、同じ family 中心でも解決済み宣言の同一性で処理の可否が変わる。 [ground と負例][ground] · [let 多相][groundpoly] · [echo・strip][groundecho] · [codec][codec] · [宣言同一性][identity]

## 軌跡と範囲

C694 監査の数え方に合わせ、名前解決済み入力だけで呼べる独立した preview または返却経路を数えた。同じ判定を共有する表示の薄い wrapper は一段に束ね、内部の残余アダプター、補題専用のコード構成、構文境界そのものは入口数から外した。認識は返却経路に接続された対応形の制限を数えた。 [前回の基準][c694case]

| 周 | 入口 | 認識段 | 数えた経路 |
| --- | ---: | ---: | --- |
| C696 | 1 | 1 | `Structural.compileGround` と共通 handler 証明書。実残余を受け取る `resumeInternal` は同じ内部コンパイラを再利用。 |
| C697 | 4 | 3 | `Emitter.preview/read`、実再開に接続する `readActual`、宣言・環境が空の `GroundChecks.candidate`、`FiniteAdapter.run/preview/checkedPreview`。認識は構成子ごとの emit、閉じた幅の検査、有限 ledger の判定。同じ実再開を読む wrapper は認識を増やさない。 |
| 計 | **5** | **4** | うち例一件を狙う回復入口と回復認識は 0。新しい外側入口または (a)–(c) の最終固定も 0。 |

独立した構文境界には C696 の試作と強化版、および C697 の `ActionScope.Proposed` がある。今回の差分は Lean で 23 + 49 の `Yulang` モジュール、4 + 10 の監査ファイル、既存の `Yulang.lean` への import 追記。既存の凍結定義と `Typing` の編集は見つからなかった。 [C696][r696] · [C697][r697] · [再現](#再現)

C697 の引継ぎは `ActionScope.Proposed` を選び、外は元の残余を保つよう指示している。この判定では handler の action にある任意の `.app` が `bounded` で false。arm の呼出しと handler 外の通常の適用は引き続き許され、必須の 13 対照は残る。`tighten` は環境条件と構文条件の下で同じ値型のまま action の即時行を固定 arity の部分行に縮める正当な補題で、`actual_handler_equiv_guarded` がその条件下で通常の名前付き head の包含へ移す。除外された callback に固定 arity を与える証明ではない。したがって、必須対照を保つだけではこの後退を検出できない。 [境界][gate] · [縮小定理][tighten] · [固定 arity での同値][guarded] · [引継ぎ][next]

## 再現

```bash
bash notes/design/supervisor-audit-2026-12-08-c697/replay.sh \
  /home/momota1029/yulang-c697-dots-2026-12-08
cargo run --locked -p yu-syntax --example syntax_guide_check -- --quiet \
  notes/design/supervisor-audit-2026-12-08-c697/README.md
```

Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。新規 worktree で `LEAN_NUM_THREADS=1 lake --no-ansi build --wfail` の対象 build が 932 jobs で成功した。`lakefile.toml` の `moreLeanArgs` は `--trust=0`。専用監査、guard を含む追加モジュール、独立プローブを `lake env lean -j 1 --trust=0 -DwarningAsError=true` で再演した。追加 86 Lean ソースは証明省略・追加公理・`native_decide` 等がないことを走査した。 [スクリプト](replay.sh) · [実行結果](verification.txt)

| 周 | 専用監査・プローブ | 公理照会 | 実行 guard |
| --- | ---: | ---: | ---: |
| C696 | 4 | 77 | 11 |
| C697 | 10 | 103 | 28 |
| 独立プローブ | 1 | 7 | 2 |
| 計 | **15** | **187** | **41** |

公理照会は依存なしか `propext`、`Classical.choice`、`Quot.sound` の範囲内。Rust 側は例の parser 検査を実行し、回復なしで構文木が得られた。全 Lake ターゲット、全体の `verify-lean.sh`、Rust テスト一式、CI、Yulang2 実機、表面例の型推論・名前解決と Lean AST への接続は今回の検証範囲外。

## I-146 の提案

1. **構文対照として注釈付き callback を `F′` に残す。** `ActionScope.Proposed` の一律の action 適用除外は採用しない。1 つの operation を持つ family、効果を見せた callback、純粋な両 arm を正例に置く。同じ key が保護された例と別 key の例では効果が残ることを検査する。未注釈版の扱いは表面から核への可視性の検査で確かめる。相互に連動する局所型の積・入れ子の既存境界はそのまま使える。 [可視性][visibility] · [独立プローブ](Probes.lean) · [I-145 §1][i145]
2. **内部の handler 規則で解決済み key と capture 条件を保つ。** 実際に返った packet から内部の `residual` 関係を ledger に移し、共有 tail と named head への変換を検査する。Common 全域で追うなら、同一 key の全ゼロ occurrence を arity に依存せず特定する内部の capture 上界を加え、同じ公開 head/tail の意味への接続を証明する。通常の request まで任意長の定数に置き換える必要はない。scope ごとに比較する案なら、固定 arity を得る条件を任意の許容入力と結果の対応から導き、現在の量化を保存する定理を先に置く。いずれも、単に固定 arity を仮定へ足すと C697 の typed result を失う。公開型に任意の残余述語を載せず、解消できない場合は実残余を保留する。 [行の等価条件][inverse] · [反例][slice] · [残余と主型の決定][decisions]
3. **同一の外側入口を一度だけ固定する。** 既存の family の再開、ground の内部コンパイル、拒否健全性を一つの経路に接続する。callback を含む正例、型なし改変の実拒否、境界外の型付き実保留を同じ入口で確認し、最初に残った一般の義務を明示した上で (a)–(c) を同時に固定する。全域の証明を終える前に、入口と量化を検証可能な形に固定する。固定周から 3 周目まで同じ入口と命題を保つ。 [I-145 §2–5][i145] · [C697 の接続案][next]

**Owner への質問はなし。** この handler の可視性と公開表示の形は T2 と §5 に規定があり、今回残るのはそれを任意の許容結果に対して形式化する接続である。 [§5.4–5.5][visibility] · [T2][t2] · [I-144 §5](../../plan/dots-inbox.md#L1832-L1834)

[r696]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/handoff/dots-cycle-696.md
[r697]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/handoff/dots-cycle-697.md
[next]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/design/2026-12-08-c697-i145-continuation.md#L3-L56
[before]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/design/2026-12-08-c696-i145-next.md#L1-L44
[oldweight]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L149-L185
[oldresidual]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L347-L363
[oldcallback]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L627-L648
[oldresult]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/spec/2026-05-31-effect-variable-subtractable.md#L693-L701
[oldmatch]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/handler-row-subtraction.md#L691-L723
[oldbrief]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/docs/effect-inference-brief.md#L35-L66
[oldhov]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/2026-07-03-hover-public-type-projection.md#L80-L109
[f]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145StructuralCompilerC696.lean#L34-L51
[pol]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145SyntacticFragmentC696.lean#L11-L80
[cert]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145ArmCertificateC696.lean#L16-L69
[oldf]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I144FragmentC690.lean#L32-L70
[controls]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I144ControlsC690.lean#L12-L38
[fixtures]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145FragmentControlsC696.lean#L15-L64
[members]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145InternalReceiptC696.lean#L55-L87
[exact]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145StructuralCompilerC696.lean#L78-L98
[resume]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145InternalReceiptC696.lean#L13-L53
[slicer]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145TailActualSourceC697.lean#L23-L38
[slice]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145TailActualSourceC697.lean#L78-L118
[obstruction]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145TailReceiptBoundaryC697.lean#L14-L45
[swap]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145TailCodeObstructionC697.lean#L18-L139
[inverse]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145TailInversionC697.lean#L8-L90
[gate]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145ActionScopeGateC697.lean#L15-L64
[tighten]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145ActionTighteningC697.lean#L18-L130
[guarded]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145RestrictedHandlerRowsC697.lean#L19-L60
[emitter]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145EmitterC697.lean#L18-L121
[receipts]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145EmitterReceiptC697.lean#L18-L90
[emitcontrols]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145EmitterControlsC697.lean#L22-L172
[batch]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145BatchPublicCodeC697.lean#L19-L177
[ground]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145DataControlsC697.lean#L23-L120
[groundpoly]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145PurePolyControlsC697.lean#L24-L82
[groundecho]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145EchoStripCodeC697.lean#L21-L83
[codec]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145SurfaceCheckC697.lean#L15-L76
[finite]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145FiniteLedgerAdapterC697.lean#L74-L113
[named]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145PublicLedgerNamesC697.lean#L14-L84
[identity]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145OperationIdentityControlC697.lean#L20-L74
[apply]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/lean/Yulang/I145EmitterDataC697.lean#L133-L150
[oldref]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/web/docs/ja/reference/effects.md#L189-L199
[oldtheory]: https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/web/docs/ja/reference/type-theory.md#L43-L71
[rowsym]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/design/2026-12-08-c697-i145-row-symmetry.md#L16-L35
[fixedforms]: https://github.com/momota1029/yulang/blob/7b91faa537e6d851f2e7e62a7c77a14d87997d69/notes/design/2026-12-08-c696-i145-fragment.md#L3-L34
[c694case]: ../supervisor-audit-2026-12-08-c694/README.md#L79-L99
[c687case]: ../supervisor-audit-2026-12-08-c687/README.md#L90-L133
[i145]: ../../plan/dots-inbox.md#L1838-L1864
[decisions]: ../../../spec/10-inference-core.md#L921-L979
[t2]: ../../../spec/traps.md#L39-L71
[visibility]: ../../../spec/05-effects.md#L105-L142
[display]: ../../../spec/07-display.md#L119-L124
[math]: ../../../spec/10-inference-core.md#L42-L87
[shallow]: ../../../spec/10-inference-core.md#L194-L208
