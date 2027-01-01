"""Check the actual order of mapped elements and non-commutative folds."""
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1])
root.mkdir()
examples = range(-37, 34)
zigzag = [(i * 47) % 31 - 15 for i in examples]
for n, update, suffix, mixed in product((1, 63, 64, 257), range(3), range(2), range(2)):
    step = ["(a+n) (b-a)", "b (0-a)", "(a+3) (b+2*a-n)"][update]
    expr = ["ask::get i - i", "i - ask::get i * 3"][suffix]
    seq = str(zigzag) if mixed else "((-37)..<34)"
    header = f"""act ask:
    our get: int -> int
my loop k a b n = if n == 0: k (a-b) else: loop k {step} (n-1)
my one i = catch ({expr}):
    ask::get x, k -> loop k x 5 {n}
    v -> v * 100
my xs = {seq}
"""
    answers = []
    acc = 123
    for x in (zigzag if mixed else examples):
        a, b = x, 5
        for j in range(n, 0, -1):
            if update == 0:
                a, b = a+j, b-a
            elif update == 1:
                a, b = b, -a
            else:
                a, b = a+3, b+2*a-j
        y = (x-3*(a-b)) if suffix else (a-b-x)
        answers.append(y)
        acc = y-acc
    for label, body, value in [
        ("map", "xs.map one", answers),
        ("sub", r"xs.fold 123: \s i -> one i - s", acc),
    ]:
        name = f"{label}_{n}_{update}_{suffix}_{mixed}"
        (root / (name+".yu")).write_text(header+"say: "+body+"\n")
        (root / (name+".out")).write_text(str(value)+"\n")

# Left or right may be empty or a singleton. Let the choice also occur
# in the suffix, with the item in register 1 and the reply in register 3.
for op, cut, direct in product(("<", ">"), (-38, -37, -36, 0, 32, 33, 34), (False, True)):
    arm = "k steps" if direct else "ping steps k x"
    header = f"""act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i {op} ({cut}): 2 else: 11
    catch (ask::get i - steps):
        ask::get x, k -> {arm}
        v -> v * 100
my xs = (-37)..<34
"""
    answers = []
    for x in examples:
        pred = x < cut if op == "<" else x > cut
        n = 2 if pred else 11
        y = n if direct else x + sum(j%2+1 for j in range(n)) + (n%2)*10
        answers.append(y-n)
    for label, body, value in [
        ("map", "xs.map one", answers),
        ("fold", r"xs.fold 17: \s i -> s - one i", 17-sum(answers)),
    ]:
        name = f"choice_{label}_{int(op == '>')}_{cut}_{int(direct)}"
        (root / (name+".yu")).write_text(header+"say: "+body+"\n")
        (root / (name+".out")).write_text(str(value)+"\n")
