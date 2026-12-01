# C566: ordinary after の正の wire を有限探索する補助

固定目標は元どおり checker の健全性・完全性で閉じる。別に checker が受理する正の wire の存在を、有限表と同じ after graph から実際に探せる。

1. `Through.cut`: 指定した中間頂点列の先頭 x を一回除く。経路は x を使わず通るか、x までと x から先へ分けられる。何度も x を経由した場合、その間のループを落とした有限 wire を返してよい。
2. `tabled`: この一頂点消去を、各実頂点対に対する `Option (List witness)` 表に保持。直入辺は実 slot lookup と checker で確定する。数値の仮の root、ambient type、名目上の unused payload は探索に足さない。
3. `planBounds`: 区間/比較だけの有向 wire を合成。alias として採るときは両方向を別々に得る。次は `(center, strict)` の二層で根の false から同根の true へ探索。実構造辺だけが strict を立てる。最後は元 ordinal の既存 checker で再検査。
4. `findOriginalPositive_exists_iff566` と `find_original_after_iff_legacy_cycle566`: exact graph/元 child から、見つかることが同じ after の旧関係と同値。返った各 wire は checker を通る。元子1の根6は片方向だけでは探索結果なし、実両方向で正の wire を供給。none は言語の safe / reject ではない。完全コンパイラ、速度最適、最短 wire は主張しない。
