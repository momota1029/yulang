# C523 G09: 元 event 表から sibling wire を生成する境界

既存の元 occurrence と event の独立な有限表を入力にする。各 request は
元位置・role・引数の lower/center/upper・出力列がすべて同じときだけ読む。
同じ request に別の event を勝手に選ばない。この実行断片は一意な物理表を
検査するが、失敗は言語の拒否ではない。意味論的に同じ複数証明を扱う
一般化は、別に独立な event 合意の定理を使う。

表から元番号の owner を読み、元の where list から対象の位置だけを除く。
残りの本物の子を順に読み、元の TreeCode/ForestCode を有限に生成する。
検証は既存の replay と同じ catalogue を使う。子は元 occurrence を
一階層だけ伸ばす。表で観測した最大パス長は、表で読める森林の深さに
上界を与える。表・読取り・最大深さのいずれが欠けても、本物の入力の
不一致や K2 を作らない。これで一般の兄弟収集や全 solver の停止性を
証明したとはしない。固定 G09Goal と SourceSupply の階層は変えない。
