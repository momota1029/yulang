# C516 | 有限見取り図を原 declaration に沿う自然数欄へ
有限 footprint は構文そのものを wire から受け取らずに移せる。入力の三つ組は実 head/raw where の名前列、clause 行は原 requirements の順、各子の引数は元の長さ、出力 target は原 clause の equation id を使って復元する。数値 payload に新しく declaration id、clause id、位置、ソース権限を供給させない。渡された原 declaration と可視/ordinal の証拠が別に必要。幅違いは失敗し、生成 payload の読み戻しは有限代表と等しい。既存 G07 wire の形式・既定 reader は更新しない。selection tape/原 frame authority の供給とは分離する。
