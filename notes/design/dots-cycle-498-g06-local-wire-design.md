# G06Goal の条件付き direct wire dispatcher

独立の frame token と実 correlation の有限 witness を分ける。
`G06ReadCorrelation498` は `DeepHead` と同じ where frame の全
引数の読みの検査を受けるだけ。可読・保留の決定やその含意は
入れない。公開する partial dispatcher は元 state の raw K2 を
先に判定し、陽性不一致は陽性の独立読み取りだけ、可読・保留は
同じ実 where 引数の下端だけを使う。旧 flat report と witness は
元 checker と同じ、lane を混用しない。

G06Goal 本体の型には correlation callback は無い。任意の
`DeepHead`／`WhereArg` を有限に実査する processor を内部化
できたことにはしない。今回の literal clause 反映はその一部。

実根が安全な場合に限って、物理添付の不正も独立の gate とする。
物理添付の通過は provenance の認定ではない。

correlation checker の厳密性は、独立に許された実 frame に限って
要求する。許されない frame の完全な checker は仮定しない。
