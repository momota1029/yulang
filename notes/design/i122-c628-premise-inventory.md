# I-122 固定前の全欄・実行 guard 照合（C628）

I-121 の任意の再帰後続へ直ちに投影を混ぜず、指示で許されたより小さい地上断片を使う。C594 の一つの `where` と I-120 の「実 release → 普通の等式で新しい利用可能な受信型を読み直す」を合わせる。これなら投影が生成する型変数を**出力だけ**に閉じたまま、projection の list 構築と default の出典を追える。親の結果は実 `list` なので、従来の名指し enum 受信ではなく、一つの素の list head が利用する。再帰本体、正の K2、K2 の二つの読みの一致はこの地上目標の外。I-121 の正負結果・命題・コードは変更せず、I-122 をそれらとの統合とは数えない。一般の Yulang の制限でもない。

対象例は spec 6.3 の実際の糖衣 `type out = list 'a::item`、一件の `where 'a: Container`、明示された `role Container` の `type item = rose`、`our x.mark: () -> str` と文字列の default 本体。子は名指し enum 型で、`impl Container seed`（spec 6.2 の本体省略）と、同名 `type item`・`our x.mark` の明示を別々のファイルで扱う。親は書かれた singleton list constructor を返す。子の等式を追ったときだけ実 item が決まる。次は実 bound receiver の plain list method。一つの明示的 where holder だけを対象とし、複数候補の投影・修飾・循環は言語拒否とせず切断外。

| 実行側の欄・本体・guard | 独立な元側 |
| --- | --- |
| 正準 UTF-8、末尾 LF、enum/role/impl ブロック、末尾の実二呼出し、role の type/signature/default と impl の optional where/type/method、q | `Canonical` と lexical fields。token、閉じた名前、literal、リスト構文の綴りを保持。源を Decode の成功として仮定しない。 |
| 実生産の singleton enum/tag、実後続 bound 名、自己シャドーなし | `Authored.producerShape`, `consumerShape`, `distinctBindings`, `WrittenEnum`。最後に同じ bound の実 source byte site を出す。 |
| root / child / next の入力 head と名前・role の一意性、順序、落選と唯一の winner | `SeatWritten`・`Chosen`・`ExactTape`。root/next の資格は書かれた method 名と list head、child は role と nominal head。関連の出力・default・採用本体を一切使わない。 |
| 親の list param、元の where の入力、投影の binder/member、1個だけの投影、親 role 出力・署名・明示本体 | `parentHead`、`scope`、`projection`、`OnlyProjectionAt`、`outerSignature`、`outerReturns`、`noParentDefaultBody`、`outerBody`。親 default はこの小断片の外。 |
| 投影の持ち主と member | `holderRole` が書かれた where role の一意な発生に固定し、`holderMember` がその role に本当にその名があることを要求。where ordinal 0・holder row・RHS の字句範囲は別々に記録。 |
| 子の空 where、閉じた default 型、実 enum の一意な出所、role 名と同名の明示型、欠落したときだけ default、型 source span | `childNoScope` と `WrittenTypeChoice` の二分岐。採られない default も `ClosedDefault` により実閉型でなければならない。明示の不一致は default で補わない。 |
| 実 method の return str、role default が同名・文字列、実明示も同名・文字列、欠落したときだけ default、role/impl の本体出典 | `WrittenBodyChoice`、`LiteralDefault` と、それぞれの actual literal field の等式。文字列を一般の method に制限しない。role にない名前や非文字列の見かけを受け入れない。 |
| 親の実 list constructor の型名/tag が選んだ child 出力と一致 | `outerBody` と `WrittenEnum`。候補選出後に照合。 |
| 生成変数、子の名前つき出力の等式、元の owner/RHS/where の span、予約と二つの物理書込み | `ExactWire.reservation` と `writes`。新しい専用番地は `8*n+parent`、子出力から実際に書いて読む。親 list の書込みは同じ source RHS 位置に結ぶ。where の名前なし入力は書かれた binder ただ1個。生成番地は名前なし引数にない。単項 list-head と単項変数の一段を対象とし、一般の Paterson 停止性は主張しない。 |
| 新しい consumer slot の before と実 write 後の通常等式、出力を再取得、次の plain list head と名前 | `ExactWire.before/after/holdingEq`。fresh な物理番地、片向きでは写さない。再帰は含めないためこの目標に正の K2 はない。 |
| 次の実 impl/role の空 where、assoc の無いこと、採った本体 | `noNextType`、`noNextScope`、`noNextOutput`、`nextBodyChoice`。 |
| issuer、完了印、phase 1 現 grant と実 bound の使用範囲、pair の完全比較 | `ExactWire` の issuer/complete/grant と byte source; 呼出し側の入力は bytes/q のみ。 |

固定する命題は `ScopedCanonicalProjectionDefaultsI122`。I-116、C610、I-118、I-119、I-120、I-121 の固定命題は編集しない。この限定では where の実 holders を一つにしており、二つある投影の解決案は選ばない。K2 の一般読みにも触れない。
