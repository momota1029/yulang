# C587 | 同じ元 Tape で書かれた enum の親・子を全件読む

データは C586 の固定 `EnumRouting` のまま。独立の基準は元 File 上の
`sourceOffer` と `Selects`（C570）。実行器は Tape 上の実 S2/S3 と復元 File を
一度使い、実 registry の元順序を保つ。名前の等しい head を結合しない。

1. 各同一 role の実 registry 行から元 impl を ordinal と source で確かめる。
2. literal where の場合は同じ受信リストで元二キーを持つ receipt にだけ着地。
   子 role の全元行を読み、拒否の断定ではなく元 rigid roster の件数を用いる。
3. 各行の ExactEnumRow と全アドレスの一致から、旧独立選出との必要十分を得る。
   元の許容構文・一意の method・実 emit・enum という固定前提を増やさない。

C586 の真正 seed / duplicate の前提を完成した実装に通す。元の raw 座標、
child count、元 ordinal の変化を点検する。K2/signed lane に入力を送らない。

## 後続の有限 wire 段の設計
ルートは今回の完成済み router に限定し、辞書の根と literal 子の両本体を
同じ S3 の ordinal から物理的に読み戻す。source report の字面一致に加えて
`ReadsProblem` と `ReadsMarks` を要求する。根と選んだ子の mark 全順序は
元 roster を投影して得る。結果を変更した入力を再計算ガードが通さないことは
C586 の report/wire 全 field 比較を使う。元 seed の親・子辞書で全前提を適用し、
実 duplicate には正の packet がないことを区別する。
