# I-107: 目標の初回固定（実引数位置 G21、入れ子比較 G20）

C443 の G21 は宣言済みの mixed kind を、元の呼出しの位置・元の可視候補・同じ実引数の両端から読むこと。効果行と値の番号空間を分け、任意の有限 arity／宣言順、rigid literal／複合 source、および本当に選ばれた元の report の写しを要求する。4.6・4.7b・6.2・10.9.6。G20 は有限深さ、異なる元の窓、inherited invariant と宣言の cov/contra/unused の区別、全 crossing と実 report を要求する。6.5 は現在 cast の節なので根拠にしない。4.7b・6.2 の宣言と比較、6.3/6.4 の元の要求と report を参照する。

両目標で I-107 の K2 前提を分離する。個々の割当てで宣言に従う双方向比較、使用位置を通る厳密段、等値だけの交通を区別。K2 の実 source graph 全体を結ぶ残件は名前つき前提に明示し、ユーザーが保留した「各モデルで何かの道／全モデル共通の道」を選ばない。正の report の安全側だけでこの前提を使う。

C535 の ordered kind tape と exact source ordinals、C537 の typed graph の位置読取りは G21 の入口側。区切った C549 までの効果 capture／部分比較は自由行と値の分離には参考だが、全ての実宣言位置・全形の rigid/compound producer や選択 trace の証明ではない。C534 の direct native endpoints、有限 used 深さの窓の crossing、三段の元 report は G20 の特別な実証。任意の多枝と実 source 全体の供給は引き続き未証明。二目標は本周では def として固定し、証明も公理化もしない。
