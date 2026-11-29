# C516 | 保存するのは元の報告そのもの
各 actual event の frame を有限の名前・元 clause の位置・元 equation id の写しへ換えても、候補 tape / ordinal と head は元のまま。body と B6 の typed RHS は同じ lexical slots への型の輸送だけで、literal wire は同じ。原 where 子の順序・occurrence・全 demand も維持。

通常の入力 emission は正規化した名前を見るが、G07WhereInputs508 はその原 clause を生で翻訳する。正規化で消える raw 変数と nominal 子の actual-mode 変数を落とさずに保存し、Read/Tracks の証拠を輸送。root の残部 binder は元の正規 head から、where use は同じ元 clause / 子 demand から読む。固定 selected report の key・verdict・辞書・literal writes は一語も変えず、全証人を保管するのではなく一つの有限 frame 代表へ正規化できることを目標にする。元 source から候補 tape や authorized frame 自体を作る producer は別で、この proof からは出ない。
