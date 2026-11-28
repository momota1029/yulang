# G06: exact-empty は width にすり替えない (cycle 495 D)
 
隠すラベルの required field は元 exact-empty に無いが、optional field は「既知の不在」と「単にマスクされた未知」を区別する。ラベル付き optional int の実 probe を一つ示して、width spine の criterion を exact-empty に延長できないことを証明する。既存の closure が計算する exact terminal を変更しない。異なるのは意味的 mask と既存の名前を同一視する際の条件であり、型エラー／選出の新規規則ではない。
