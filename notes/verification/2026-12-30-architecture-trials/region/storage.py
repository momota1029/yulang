"""Integer range writes. Keep aliases of the input and the first revision."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()

def sample(name, span="(3..17)", view="xs", offset="1", value="0-9", again="25", setup="",nested=False):
    (out/(name+".yu")).write_text(rf"""my f n =
    my xs = {span}.map \j -> j
    my $row = {view}
    my old = $row
    &row[{offset}]{'[4]' if nested else ''} = {value}
    my first = $row
    {setup}
    &row[0] = {again}
    (xs,old,first,$row)
say: f 15
""")

sample("range")
sample("suffix",view="case xs:\n        [_,_,_,_,..ys] -> ys\n        _ -> []")
sample("middle",view="case xs:\n        [_,_,..ys,_,_] -> ys\n        _ -> []")
sample("prefix",view="case xs:\n        [..ys,_,_] -> ys\n        _ -> []")
sample("nested",view="[xs,xs]",offset="1",again="xs",nested=True)
sample("negative",span="((0-12)..2)")
sample("dynamic",span="(1..n)",offset="n-1")
sample("empty",span="(3..<3)")
sample("singleton",span="(4..4)",offset="0")
sample("past",offset="15")
sample("large",span="(9223372036854775801..9223372036854775810)")
sample("minimum",span="((0-9223372036854775810)..(0-9223372036854775800))")
sample("wide",value="9223372036854775808")
sample("widen",again="9223372036854775808")
sample("two-writes",setup="&row[3] = $row[1]*n")
