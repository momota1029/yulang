# C578: literal nominal where から旧 read への二つの境界

元の seed の ShowPack 実装は、名目型の一引数 `list 'a` の変数を bare literal `where 'a: ShowAtom` で参照する。これは record の開いた末尾の変数ではない。実行器と旧 raw 問題の境界が閉じても、次の二つを混ぜない。

1. **子の位置と G06 の対象範囲。** 元の receiver 式の raw index 0 は left=42、右辺は `list` の子へのスロット 43。元宣言の ordinal 2／visible 0、literal where の byte [269,287)、binder 22、元 child role 2 から、bare-variable 引数を出力なしの child request [10,0] に渡す。G06 C498 は open-record-tail を拾う検査で、実際に読みに行っても `list 'a` の単なる名目位置には適用できない。正しい registry と child の位置でもこの差は残る。
2. **実 raw 式と旧 PrecheckedHead の型解釈。** 子の見える declaration は ordinal 0 の ShowAtom seed。引数 43 の `NamedItemRow` は raw 1、作者 1 に置かれる。`Read` はその普通の式から名目形を読める。一方、静的 C577 の constructor metadata は意図的に `unclassified` を保存する。旧 `compileQuery` は型解釈を使うので、そこで古い `PrecheckedHead` がないことは式や位置の欠損ではない。既存の constructor table に invariant 宣言を後付けして済んだとはしない。

次は、original source の nominal parameter に対する独立な位置と読出しを設計し、record-tail と混同しない。型解釈は actual syntax/source の証拠で接続する。まず enum だけの正例で `OriginalRosterCell`、source author/first/Read の同時充足を検証し、C561 の全入力まで進める。その後で「同じ根を持つ」入力と、実際にまだ raw item 型が露出しない再帰入力を区別する。同じ語彙や普通の slot があることから、K2 観測や NoFalseRejection は得られない。
