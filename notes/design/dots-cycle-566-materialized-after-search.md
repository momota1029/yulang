# C566: 正の探索表をデータとして保持した実行対照

`MaterializedSearch566` は有限表の各段を lookup 関数だけでなく実 `Materialized.rows` に置く。束縛と strict の二表を前段データとして渡す。proof の `findOriginalPositiveMaterialized566_matches` により、**任意の finite graph, 任意の元 ordinal** で、返る Option の内容が元の厳格に証明済み `findOriginalPositive566` と同一。 checker や C565 固定命題の変更なし。元の証明用表の runtime auxiliary は制限内に結果を返さなかったので、使用する実行入口は具体表の方で検証した。一般規模の速度や最短 wire は主張しない。

新 ordinary variant の同じ元 0,1,2 と範囲外3を `#eval` した結果:
- before: [true,false,false,false]
- 一方向だけ: [true,false,false,false]
- 実 after: [true,true,false,false]
- after の元子1に供給した wire は再検査 true、参照 slot [10,5,4]。構造 slot 10、実比較の両方向 5 と 4。不在は言語の安全・拒否札にしない。
