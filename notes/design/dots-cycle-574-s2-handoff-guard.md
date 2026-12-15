# C574 から S2 への境界メモ（新しい目標の固定ではない）

入力を C570 の File/実 Call と C573 の独立な ExactTape に結ぶ。今周の Emit574 が tape を実際に作るので、次に checked table・選出・モデル・authored stamp を前提として渡す必要はない。S2 の目標は次周に、もとの [C570 段分け](dots-cycle-570-surface-a1-fixed-goal.md) のとおり固定する。

- 元列の宣言番号 i と registry ordinal j を区別する。role の同名 method は S1 が全席を保持し、root の一意性は必要な場面に限って独立な RootRole と照合する。where 子の binder と参照 role は別の元事象。decl/where/span だけを arbitrary authored stamp と同一視しない。
- raw 計算を固定 C570 `SourceEquation`・`SourceInterval` と両方向で照合する。実呼出し q の receiver は list の項を持つ。enum 項は実 type origin。int 注釈つき自己再帰では、record RHS の `rhsType i` と binder の `returned i` を分け、生成するのは RHS ≤ return だけ。再帰呼出しを項に入れるときは return と item の実 alias を使い、逆向きの RHS 辺は作らない。
- K2 の観測 head は raw テープからは得られない。実際の構造を読む枝には、固定 [spec §10.21](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/10-inference-core.md) の独立な正則再帰型との接続が必要。where が読む再帰受け手を未解決のまま残すことと、実装された K2 拒否を混同しない。
- member RHS の読み出しは `BodyExact` の raw bytes と元 span。 [spec §3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md) の `%{式}` は値の束縛と Display を別に要求する。元の独立な選出だけを補間の型付け証明にしない。機械的に「raw quoted = 型検証済みの str 値」と置かず、引用部分の出所と式の型付け義務を分離する。

次周の実例は seed と Keep の実ソース。別の確認として ShowPack の再帰 receiver、及び同じ場所の引用 raw 内容の変化を照合する。S2 の最初の周に固定する命題の前提全体を同時に満たす実例を、I-112 のとおり示す。本メモでは型付け規則を新しく決めず、凍結した C570/C573 を変更しない。

## 実 input で確認した境界

- [再帰 ShowPack 実例](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle574I111S1Unsettled.lean): 元 `[loop 0].show_pack ()` は SyntaxScope と実 CallAt を満たす。元 receiver は statement 9 を指す。正の選出が出ない理由は参照選出の literal where seat が `unsettled` だからであり、K2 の結論ではない。S1 はその実データも失わない。
- [同じ byte 範囲の `"%{z}"`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle574I111S1RawBoundary.lean): receiver/引数のどちらの binder 名でもない `z` を書いても、旧 `SyntaxScope`、実 call と元 `SelectsDictionary` は同時に成立。従って三つを補間の型付けや値の取得の仮定代わりにはできない。S1 はその raw bytes を元 `[313,319)` の子に保持する。ここで実パーサの診断やユーザー言語での受理は主張しない。
