# G06: 同じ元 tail から実 alias 行だけをたどる (cycle 495 G)

direct width 行が元 tail 座標そのものに無くても、元の State に載った明示 alias 行の順序付き有限列で定義行へ届く場合を追加する。各 hop は元の実 raw row ordinal・方向・両端と、供給済み Attached の実 visible 行を確認する。逆向きも Alias の既存規則でのみ許す。最後の actual width 行を見つけるだけでは元 tail を知ったことにしない。任意の可解 State・提供 provenance・正しい wire なら、同じ fitting model における元 mask/元 tail 同値と隠す外ラベル不在が同値。有限 witness の exactness であり、bounds 経由のすべての alias を探索しない。completion、actual where 発行、候補選出、G04 の権威は作らない。
