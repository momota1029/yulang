"""Local handler variants and deliberate deoptimizations."""
import sys
from pathlib import Path
out=Path(sys.argv[1])
out.mkdir()
def emit(name,s):
    (out/(name+".yu")).write_text(s.strip()+"\n")

def trial(name,check="std::int::mod x 3 == 0", bad="x", normal="std::int::div x 2",
        handler="0-v", success="v", combined="s+safe(half i)", items="0..<191", before=""):
    emit(name,rf"""act bad:
    our oops: int -> never
{before}my half x = if {check}: bad::oops ({bad}) else: {normal}
my safe(x: [bad] _) = catch x:
    bad::oops v, _ -> {handler}
    v -> {success}
say: ({items}).fold 0: \s i -> {combined}""")

for n in [0,1,63,64,65,127,128,300,1024,10000]:
    trial("items-"+str(n),items=f"0..<{n}")
trial("negative",items="(-195)..32")
trial("arithmetic",bad="x+3",handler="std::int::mod (3-v) 8",success="v*v",combined="safe(half i)-s")
trial("descending",check="x > 55",normal="x*x",handler="42")
trial("first",check="x < 70",handler="0",success="v-5")
trial("nested",normal="if x > 100: bad::oops (x*2) else: x+9")
trial("never",check="x < 0",handler="std::int::mod 3 0")
trial("always",check="x > (-1)",normal="std::int::div 0 0")
trial("zero-in-guard",check="std::int::mod 34 (x-151) == 0")
trial("zero-on-throw",bad="std::int::div 5 (177-x)",handler="8")
trial("zero-in-handler",handler="std::int::div 500 (v-120)")
trial("zero-on-return",normal="std::int::mod x (145-x)")
trial("zero-in-success",success="std::int::div 88 (v-43)")
trial("overflow",normal="x*2000000000*2000000000")
trial("product-overflow",normal="x*8+9",handler="v+7",combined="s*3+safe(half i)")
trial("alias",bad="x+1",handler="v*3",normal="x*4",combined="s+safe(half s)")
trial("side-arm",handler='{if v == 120: say "ok"; 1}')
trial("side-ret",success='{if v == 50: say "ok"; 2}')
trial("boxed",items=r"((1..211).map: \i -> if i == 87: 98765432109876543210 else: i)")
trial("words",items=r"((1..211).map: \i -> i*3-5)")
emit("resumed",r"""act alarm:
    our problem: int -> int
my calc n = if n < 100: alarm::problem (n+2) else: n
my recover(x: [alarm] _) = catch x:
    alarm::problem v,k -> k (2*v) + k (v-1)
    n -> n
say: (0..<250).fold 0: \s i -> s + recover(calc i)""")
emit("outer",r"""act stop:
    our out: int -> never
act bad:
    our oops: int -> never
my g i = if i == 119: stop::out i else if i < 100: bad::oops i else: i
my trap(x: [bad] _) = catch x:
    bad::oops v,_ -> 0-v
    v -> v
my body n = (0..<n).fold 0: \s i -> s + trap(g i)
my outside(x: [stop] _) = catch x:
    stop::out v,_ -> 3*v
    v -> v
say: outside (body 300)""")
emit("repeat",r"""act bad:
    our oops: int -> never
my f i = if i < 10: bad::oops i else: i
my trap(x: [bad] _) = catch x:
    bad::oops v,_ -> 0-v
    v -> v
my use_it n = (0..<n).fold 0: \s i -> s + trap(f i)
say: (use_it 99, use_it 333, trap(f 7))""")
print(len(list(out.glob("*.yu"))))
