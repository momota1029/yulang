# C560: G04Entry の存在命題と、実行できる signed 検査を分ける

I-109 G04Entry の 2 / 3。C485 の固定命題はいじらない。I-93 の元相内の型商と I-108 の新端点グラフを混同しない。

## 固定された命題の読み方

`G04Entry : Prop` は、各既存 `FullProblem` と同じ current に対する `CheckedTable` について、同一の Bool 関数が五つの条項を満たすという存在命題。Lean の型は計算可能性を別には要求しない。一方、元ソースを有限データで確かめる checker の実装には、古典的真理値を読むだけでは足りない。この二つを明示的に分け、後者の完了として報告しない。

## 試す構成

1. 元問題・表・位置表・関係・prior・report・wire を固定。独立した元の `TypedInput` があり、同じ `basis.ExactFor` と `IssueIsFaithful`、実引数根全部の安全とガード、report の一致を満たすという Prop をそのまま記述する。既存の語彙を強めも弱めもしない。
2. 旧×旧は旧 `check_full_flat` にそのまま渡す。混在二組は false。signed×signed の**存在証人**だけは上の Prop の古典的真理値で定義する。これ自体はコンパイラへ入れる受理器を与えない。実際の wire 供給と意味保持を別に証明しなければ、定義だけでは固定目標は閉じない。
3. 独立 event と prior の照合、および根リストがある入力から、C480 の event-wise existence で忠実 wire を得る。同じ根リストを保って他の入力や根を選び直さず、`event.report` を受理する。source/released と記録有無の三つの既存場合を再利用する。
4. signed 受理から同じ event を得て、既存 `declarative_trail_reads_existing_edges_and_returns_at_the_terminal479` で正負と実 suffix を、`enters.edge` と既存の `rootSafe` で先頭を、忠実 wire の exact route で位置列を確定する。独立な `independent_input_has_one_walk_in_every_original_full_fit479` の同じ式をそのまま返す。walk をモデルごとに選ばない。

## 実行版で未確認の境界

`readSourceIssueAtRoute` の添付・stamp・geometry の成功は `Read/ExactFor` の逆引きではない。release の有限 payload は write と origin ordinal だが、独立 event の `CheckedPhase` と対応する実 world/board/grant は別。任意の signed report に後付けはしない。根リスト `List (Fin n)` についても、既存チェックが直接受け取る checkpoint 証人列とは区別する。これらの関連の名前を明記し、実行版の証明が得られなければ「存在命題のみ」と記す。

次段 SourceLedger の生産、G07/G08、G03b、G20/G21 はこの周には着手しない。
