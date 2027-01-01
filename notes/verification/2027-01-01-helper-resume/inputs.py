"""One or two calls between a shallow handler and its raw continuation."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=False)
n = 4096
s = n * (n - 1) // 2
invoke = "my invoke k x = k x"
suffix = "ask::get i * 2 + 1"


def case(name, answer, helper=invoke, arm="invoke k x", body=suffix, local=""):
    # The resumed suffix maps each response r to 2*r + 1. The normal
    # clause would multiply this by 100 if the handler were reinstalled.
    pre = helper + "\n" if helper else ""
    setup = "    " + local + "\n" if local else ""
    source = f"""act ask:
    our get: int -> int
{pre}my one i =
{setup}    catch ({body}):
        ask::get x, k -> {arm}
        v -> v * 100
say: (0..<{n}).fold 0: \\s i -> s + one i
"""
    (out / ("h_" + name + ".yu")).write_text(source)
    (out / ("h_" + name + ".out")).write_text(str(answer) + "\n")


case("identity", s, body="ask::get i")
case("suffix", 2*s+n)
case("reversed", 2*s+n, "my invoke x k = k x", "invoke x k")
case("caller_before", 2*s+7*n, arm="invoke k: x + 3")
case("callee_before", 2*s+7*n, "my invoke k x = k: x + 3")
case("caller_after", 3*s+n, arm="invoke k x + x")
case("callee_after", 3*s+n, "my invoke k x = k x + x")
case("chain", 2*s+n, invoke + "\nmy relay x k = invoke k x", "relay x k")
case("capture", 4*s+n, "", local="my invoke k x = k: x + i")
case("choice", 2*s+n+6*(n//2), invoke + "\nmy adjust k x = k: x + 3", "send k x",
     local=f"my send = if i < {n//2}: invoke else: adjust")
case("twice_inside", 4*s+4*n, "my invoke k x = k x + k(x+1)")
case("twice_outside", 4*s+4*n, arm="invoke k x + k(x+1)")
case("direct", 2*s+n, "", "k x")
