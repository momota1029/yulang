# C523 G09: typed event の供給を、既存の元 frame と B6 再読取りまで下ろす

入口へ既に出力済みの Event を渡す必要はない。独立な元 frame の表に対し、
C509 の realizeCheckedSelectedFrame509 を元順で使う。各 B6 を元 request、
元 impl ordinal、元出力 ordinal と元 body で読み、そのままの穴なし event
表を作る。欠けた B6 を無出力に変えたり、slot を詰めたりしない。この版の
保守的な有限入口は未読の frame があれば曖昧を生成しないが、言語を拒否しない。

意味の定理は、できた表を読むことと、C509 の元 frame からその位置で直接
読むことの一致。次に同じ出力を使う G09 の observable 入り口へつなぐ。
全 compiler が元 frame 自体を供給すること、他相が停止していることは
この適合範囲には含めない。
