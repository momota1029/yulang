# C525 / G11: 元の明示関連型と出力番地

状態: Draft (2026-11-30)。C443 の G11 / C419、spec §6.1/6.3。G10 の勝者と I-104 の書込み後意味を変更しない。

- 入力は任意の FullProblem と元の型付きフレーム、宣言の識別性。手渡すのは元の B6 atlas で、新しい期待 RHS・target・レポートを producer の引数にはしない。ここでの全出力は明示 RHS に限る。default（G12）・表面構文からの atlas 生成・全 resolver は対象外。
- 独立な判断は、各実 output ordinal に対応する実明示 equation と NamedMixedOutput401 の source lookup・同じ atlas 番地・元 lexical slot からの組立、元の長さを保つリスト。複合 RHS は既存の kind 付き mixed tree をそのまま使う。
- 実行版は、その実フレームの元 output をすべて読み、明示枝だけで順に元の保持行を作る。report checker は順序も含む全行を比較する。
- 固定 G11Goal: 任意の問題・フレームで、この独立な全リストと producer/checker の受理が一致する。各出力は元の occurrence/宣言 ordinal/出力 ordinal と固定 target に戻り、全モデルで元の型付き RHS と同じ値を読む。型等式がモデルに成立するとは、同じ行を append した後の FitsFull でだけ述べる。
