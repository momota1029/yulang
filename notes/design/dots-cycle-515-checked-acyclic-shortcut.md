# C515 | 実辺全てを照合して singleton SCC を短絡
DFS 終了順の候補は証明の根拠にしない。元の有向 literal edge すべてで a=b または position(a)<position(b) が成立するときだけ、旧 SCC list を singleton として返す。自己辺は削除・無条件到達に変換しない。失敗時は既に等しいことを示した索引 SCC に戻す。任意の有限支持付き pool と辺で、同じ最初の代表、同じ順序、同じ table record。候補生成が任意の DAG で常に成功することはこのサイクルの受理条件ではない。
