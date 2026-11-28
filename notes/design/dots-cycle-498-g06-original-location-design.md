# G06 の元位置を実 authored frame から構成する

独立に渡された元 frame に対し、元可視候補の index、head の引数、
open binder、元 clause index とその where 引数 index を読み直す。
固定宣言テーブルの ordinal と同じ宣言を検索し、正規化後の構文で
binder が実 open tail かつ当該 where 表現に使われることを確認。
元の子は `frameWhereKids400` の同じ clause 位置から取る。
任意の原位置記録があれば同一記録が executable に構成される。

frame を選ぶ証拠や子が実際に発行されたことは生成しない。
`DeepHead` / `WhereArg` を実 ordinary state から構成する問題も
独立な後段とする。
