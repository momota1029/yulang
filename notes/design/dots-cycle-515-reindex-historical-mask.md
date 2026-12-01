# C515 | 一度計算した順位語の旧 site 順への再配置
基準は元 raw の active names の初出順（site を含めない）。site が基準列内 i 番目なら、低い i bit を保ち、i 番目を一度除き、高い bit 群を低い方へ 1 bit 詰めてから site bit を末尾の低位に置く。site が基準列に無ければ単に低位に新規 bit を足す。整数名の順序・alias の順序を使って旧列を並べ替えない。

定理: 任意の名前列 L（重複を許す）、任意の site と任意の Bool predicate で、基準順位語と実 site bit からの再配置 = mask ((site :: L).eraseDups) predicate。後で四サイトの各出力順・色・拒否に保存を引き上げる。
