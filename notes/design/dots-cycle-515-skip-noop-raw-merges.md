# C515 | raw alias の同値な自己 merge を省略
元の merge は同じ物理名、または既に同じ label でも address list 全体を書き直していた。両方の場合、元のリストが値も順序も変わらないことを全 table で証明して早期 return する。旧 alias seed や真の片方向辺・自己辺の厳密な到達は変更しない。ここで省略するのは alias の恒等な書き直しだけ。
