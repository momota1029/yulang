# C555: 今ある元宣言の読み取りが指す centre

I-107。C554 で与えていた外部の centre ID を、既に存在する `SourceHead` / `DeepRead` の読取りから得られる局所的な範囲に進める。`Capture.center` は実名を持つ ordinary assignment slot。`Model.nativeSyntax` で名義端点を読める、あるいは parser が同じ場所をすべて供給する、とは別。

- 既存の `ValueBind` から、実 read が出す value leaf の端点と `capture(binder).center` の意味を、fitting model の型と普通型の比較でつなぐ。候補生成のラッパが新しい centre を選ぶ実装にはしない。
- C534 の元の三段 actual read の binding 群を直接使う。真正な centre 番号35と、C554 で別に裏づけた ordinary 値31が区間に入ることを区別する。両方が意味上入る例では、中心の出所を意味比較からは復元できない。
- 元の syntax・visible trace・native endpoint と ordinary centre の違いを維持。未決の K2 中継・モデル間の量化、G20/G21 の目標、未供給の一般 producer は変更しない。
