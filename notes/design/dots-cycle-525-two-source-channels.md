# C525 / 明示 RHS と named/ordinary の二つの根拠

状態: Draft (2026-11-30)。I-93、I-103、I-104、I-106 と spec §6.3/6.5。意味論の追加はしない。

- C524 の実 mixed demand は lower 22 に本物の declared view があるが、ordinary alias class には定義行がない。旧仮定の下では candidate path の手前で両符号の checkpoint が不可能。positions の並べ替えや scope witness の変更では修復できない。
- named view と ordinary assignment は現在別のチャネル。どちらも充足する既存 model は、22 の ordinary assignment が bool でも実 named view `(13,20,bool)` を持つ。従ってその view を ordinary variant/nominal 等式として出力すると正しいモデルを捨てる。既存モデルを吻合させる前提を暗黙に足さない。
- 同じ view 表でも、別 fixture で元 ordinary root に現実の戻り辺があれば raw K2 が正に変わる。認可済み declared-mode 観測を後続で使う場合も、ordinary root K2 は先に独立に実行し、bounds を raw alias や nominal body の辺に変換しない。今回の mixed 選出は明示された独立 gate を前提にする。
- B6 の明示 RHS は旧型計画の判定形を選び直さず、実 RHS から構成する。実 arrow body 由来の宣言は row 共変＋value 不変を導き、row と value の実 center は別の射影。inherited invariant の比較では row を interval で保持するが、元 parameter metadata を書き換えない。row のみ異なる二つの適合モデルを ordinary Expr は区別できない。
