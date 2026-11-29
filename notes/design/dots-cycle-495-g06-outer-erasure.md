# G06: mask の可視 outer spine と masked terminal (cycle 495 H)

名前を生成しない、同じ carrier 内の同値式。隠し集合に入っていない prefix を通す際は payload の mask をしない（nested 同名 field は残る）。既に親のラベルが hidden ならその prefix だけを消す。任意の有限 spine で hidden field を全て除いた後も、任意の末尾を裸に戻すのでなく、末尾の mask をそのまま残す。非 field 観測の width profile は末尾への明示仮定（空 width と exact terminal は例、非 record scalar や bottom は自動でない）。closed where 選出や新しい演算構文を足さない。
