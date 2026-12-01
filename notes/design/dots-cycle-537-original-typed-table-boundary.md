# C537: 閉じた型付き表と本番の K2 を分ける

限定断片では元の頂点と辺を埋められる。値の nominal 頂点は C536 の同じ lower（logical name）を持つ元入力に結び、任意の原番号・並びの全子に、型・行付きの元参照、または元行で確認した ground 色を要求する。型 atom 二つの両方向または row empty 向きの atom と、元の inline literal を各々必要な位置から読む。宣言の名前や raw natural の一致だけでは同一視しない。全頂点は別々の元 ticket で読み戻し、export した **型付き** 名前は一意。graph の未解決点や型違い辺・未読 unused も残さない。閉じた表の正負は旧有限 quotient に渡すが、独立な有限表に相対的な戻りである。

重要な非同一性: 全順序子の構造観測と、宣言の両方向比較は、unused を変えられる場合に異なる。同じ layout の未使用 value だけ Bool→Str としても、両方向の `ContextDerives` が任意の代入で成立するが、全構造観測は深さ2ですでに異なる。これは I-93 の「等しい型」をどちらに決定する証明ではない。安全な次段では、仕様が要求する等しさと、現在の sorted graph 観測が一致する範囲を具体的な定理として先に示す。

実例の 1 と 5 の raw nominal 行はどちらも edge 5 に入り、1 に戻る物理辺はないが、同じ有限構造観測を持つので scoped quotient には戻る。型 5 と効果行 5 は同時に存在する別頂点。循環する元 State に実際の旧 regular block の適合モデルがある。調べる literal は位置 #3 の Int だけで、循環がある unused binder 自体は候補の proper visit ではない。raw root の既存優先・候補の許可/release・G10 の判定への昇格はこの結果に含まれない。
