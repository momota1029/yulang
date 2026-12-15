# I-111 S2 第一周：実 S1 tape からの構文型付けと raw 行

[固定 C570](dots-cycle-570-surface-a1-fixed-goal.md) の第二段を、同じ元 File・元 call・既に証明した [S1 エミッタ](dots-cycle-574-s1-emitter.md) に結ぶ。この周は `SurfaceS2Goal575` の固定と実入力への適用までで、一般の S2 生成器は実装しない。

- **入力と量化**: `∃ lower : Tape → Option TypedPrefix`。任意の same C570 located File、q、c に対して、仮定は元の `SyntaxScope f` と `CallAt f q c` のみ。`Emit574.emit f q` の実 S1 tape と独立 exactness、およびその同じ tape に `lower` を適用した出力と独立 `ExactPrefix` を要求する。CheckedTable、役割の先選出、typed author、成功モデル、G04/G07、signed lane を caller に置かない。
- **元 occurrence**: q、RHS 全体の span、末端の unit token の元 bytes と span、list receiver と値項の別 slot、戻りの str タグ、列挙タグまたは先行する再帰 binder の実読みを分ける。全 role 候補 `methodRoles` を元順から読む。 `rootRole = some (i,name)` は独立 `RootRole` と同値。曖昧でも tape と型付けの元情報を拒否する必要はなく、未決定の役割は `none`。
- **再帰・制約**: 各実再帰文について元 parameter 名・元の int 注釈 slice を読み、RHS slot と return slot を別に持つ。C570 `SourceEquation`、`SourceInterval` の両方向の集合被覆を要求する。RHS ≤ return は一方向。呼出し項の alias は return 側の別軸であって、逆向きの RHS 辺を作らない。候補表や任意の ambient 対称辺を入れない。
- **境界**: これは [spec §10.8.2 と §10.21](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/10-inference-core.md) の前に必要な written typing 導入・raw 生成の段。正則再帰 head の計算、モデルの有無、where で再帰 head を読んだ場合の K2 判定、Yulang の最終 checker の健全性はここに入れない。C570 `BodyExact` の引用 raw と、[spec §3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md) の補間で実際に必要な束縛・Display は別。[C574 境界対照](dots-cycle-574-s2-handoff-guard.md) の `"%{z}"` に型付け済み stamp を付けない。

I-112 に従い、実 seed、再帰 Keep、選出が保留の再帰 ShowPack、同名 method の実呼出しについて、同じ元の前提を Lean で確認した上で固定命題を適用する。S1 source の成果は変えない。

## 二つの実 S2 出力の独立照合

- `Seed575.seedTypedPrefix` は元 seed に全条件を満たす。role は実 `(5,"ShowPack")`、enum 項は元 0、元 `int` 注釈の範囲は `[421,424)`。raw 方程式 3 本（receiver、enum 項、再帰 RHS）、raw 辺 `(37,36)` のみ。
- `Keep575.keepTypedPrefix` は同じ再帰定義を使う実 Keep 呼出しで全条件を満たす。role は元 `(7,"Keep")`、receiver の項は先行 return 9。方程式 2 本、raw 辺 `(37,36),(36,43),(43,36)`。reverse RHS `(36,37)` は、元規則の各 slot の剰余からどの元行にもならない。これは solver が後で導く型等式を決める主張ではない。
- 実 S1 tape と独立照合した具体の二つであり、一般の `Tape → Option TypedPrefix` を構築・検証したわけではない。

## 独立な弱さ・強さの対照

同名 method の実入力では `[(5,"ShowPack"),(9,"Spare")]` の両方に元 `str` token を読み、unit token `[525,527)` を持つ typed occurrence は exact、`rootRole=none`。その同じ入力で typed root を勝手に 5 に固定すると失敗。seed unit の範囲を一字ずらす、再帰の int 注釈の同じ幅をずらす、Keep の実 alias `(43,36)` を落とす場合もそれぞれ exact ではない。いずれも S2 の独立条件そのものに対する実例で、選出判定を実装したという意味ではない。

- 元の第三入力 `[loop 0].show_pack ()` も手で組んだ `TypedPrefix` が全条件を満たす。実 478 byte、unit `[475,477)`、2 方程式と `(37,36),(36,43),(43,36)`。一つの written role はあっても、C570 の独立参照選出は正にならない。exact S2 を選出成功や K2 判定に使用しない。
- 競合 role を追加した別実入力では再帰文が 9 から 10 に移動する。元 `int` は `[468,471)`、return/RHS は 40/41。元の `SourceInterval` は新しい `(41,40)` を認め、旧 `(37,36)` を拒む。fixture の旧番地を機械的に使い回さない。

## 次周の UTF-8 窓の補助検証

[独立の byte preflight](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle575I111S2ByteWindowPreflight.lean) で、元の正確な全範囲の bytes が prefix・token・suffix の連結なら、元に対する prefix の UTF-8 byte 数からの切出しがその token と一致することを証明。末尾 token の場合も確認した。Bool の source spelling 照合に使う String 版と、直前に多バイト文字を置いた実 byte 対照も通過。この補助だけで `SourceSpelling` から一般の typed prefix を構築・証明したとは数えない。

## 次周の組立順（設計、未実装）

1. S2 の実引数は `Tape` 一つだけ。そこから `String.fromUTF8? t.rebuildBytes.toByteArray` と `t.rebuildStatements` を `Option` で読む。C574 の実 S1 tape の二つの復元式と `actualCall` で同じ File、q、c を得る。別の original File や caller の型表を引数に足さない。raw List UInt8 が String の元 bytes ならこの decode が `some` の元 String になる一般補助は strict Lean で確認済み（`List.data_toByteArray`、`Array.toArray_toList`、`String.fromUTF8?`、`dite_eq_left`）。
2. 再帰注釈は元文の全 spelling を prefix・`"int"`・残りに分ける。unit と role の `str` は末端の token。`SpanScope` の内包、`SourceSpelling` の exact UTF-8、`atOffset` の位置式から上の byte-window 補助へ。任意の不正な tape の panic を使わず、範囲外は `Option` で扱う。
3. item の元は `sourceItems` の実列から読む。enum は元 type name の一意性、再帰は一件上限と `Binds` の prefix 探索で earlier 0-based ordinal を照合する。role の `methodRoles` は全列を元順に保持、単一要素のときだけ `RootRole` の `some`。ここで選出の成功を問い合わせない。
4. `source rows` は同じ元 statement から受け手、enum 項、各実再帰 RHS を列挙。戻り側の pair を本物の再帰項のみ追加。各列を `SourceEquation/SourceInterval` と両方向で等価にし、重複する再帰 receipt も作らない。S3 の registry と著者証明、S4 の head 観測にはまだ進まない。
