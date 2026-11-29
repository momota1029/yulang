# G06: 元三位置の検査が実際に読む provenance の有限 footprint (cycle 495 J)

与えた三位置 wire の実 alias 経路と最後の width 行の有限集合だけを列挙する。この集合に関する visible 行の包含が成り立つなら、元 raw/候補は同じまま検査は true を保持する。また同じ集合上で visibility が一致するなら、外の completion をどう変えても同じ bool。completion 証明の生成や候補合成の不変性ではなく、明示した受理 witness の有限観測の正確なフットプリントである。ある owner に頼らなくても別の source が同じ行を裏付けるケースも、その行が visible かだけを見る。
