# G06: 一段の compound record を含む where を元 where 配置で読む

variable-only の手順を、literal 変数と、一段の record
`{ l: 'field, ..'tail }` の混在した実 clause に延長する。
compound の三位置は元 frame の `useArg` で得る名前を使い、
各位置の実 record 行と両 lexical 捕捉の bounds を要求する。
where argument list に新しい名前は作らない。

成立するのは直接 ordinary 行の経路。alias や別の compiler
表現で読める任意の構文について逆向きの完全性は未達。子の
readiness、K2、発行・選出をこの相関前処理と混同しない。
