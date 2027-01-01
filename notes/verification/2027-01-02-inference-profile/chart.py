"""Draw the selected call paths. Every bar uses the same denominator."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

counts = Counter()
inclusive = Counter()
children = defaultdict(set)
for line in Path(sys.argv[1]).read_text().splitlines():
    key, n = line.split()
    path = tuple(key.split(";"))
    for label in set(path):
        inclusive[label] += int(n)
    for i in range(1, len(path)+1):
        counts[path[:i]] += int(n)
        children[path[:i-1]].add(path[:i])

root, = children[()]
total = counts[root]
depth = max(len(k) for k, n in counts.items() if n / total >= .004)
height = 126 + 32 * max(depth, 11)
print(f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1280 {height}" role="img">
<title>Yuami · check_at の呼び出し経路</title>
<rect width="1280" height="{height}" fill="#f7fafc"/>
<g fill="#17344a" font-family="sans-serif">
<text x="32" y="34" font-size="21" font-weight="bold">Yuami   /   check_at の CPU 標本</text>
<text x="1248" y="33" text-anchor="end" font-size="16">{total:,} samples</text>
<text x="32" y="61" font-size="14">上から下へ呼び出す。幅は全標本に占める割合。主な関数に絞り、幅 0.4% 未満の枝は省略。</text>
<text x="32" y="{height-16}" font-size="13">各段の余白には、選択した関数の先に表示対象の呼び出しがない標本も含む。</text>
</g><g font-family="monospace" font-size="13" fill="#102d41">''')


occupied = []


def bar(node, x):
    label = node[-1]
    share = counts[node] / total
    w = 1216 * share
    y = 82 + 32 * (len(node)-1)
    if share < .004:
        return
    if 241 <= y <= 430:
        occupied.append((x, x+w))
    color = "#d3dfed"
    if label.startswith(("Source.", "solve_component", "Driver.infer", "Driver.check")):
        color = "#9ddbcf"
    elif label.startswith(("Graph.", "handler.")):
        color = "#a4cdf4"
    elif label == "Driver.expand_call":
        color = "#ffca83"
    elif label in ("rowan", "mimalloc"):
        color = "#e0c3eb"
    print(f'<g><title>{label} · {counts[node]:,} ({share:.2%})</title>')
    print(f'<rect x="{x:.2f}" y="{y}" width="{w-1.4:.2f}" height="30" rx="3" fill="{color}"/>')
    friendly = {"Source.local_functions": "local fn", "solve_component": "solve",
                "Driver.check_expression": "check", "Prelude.link_with_lock": "link",
                "mimalloc": "mi"}
    for text in [f"{label}  {share:.1%}", label, label.split(".")[-1],
                 friendly.get(label, f"{share:.1%}")]:
        if 8.2 * len(text) + 8 <= w:
            print(f'<text x="{x+w/2:.2f}" y="{y+20}" text-anchor="middle">{text}</text>')
            break
    print("</g>")
    for nxt in sorted(children[node], key=lambda k: (-counts[k], k)):
        bar(nxt, x)
        x += counts[nxt] * 1216 / total


bar(root, 32)
# Place the key only if a different profile has room for it too.
if all(end <= 400 or start >= 875 for start, end in occupied):
    print('<text x="420" y="272" font-family="sans-serif" font-size="15" '
          'font-weight="bold">全経路での出現率　再帰は各標本で一度だけ数える</text>')
    for i, name in enumerate(("solve_component", "Driver.expand_call", "Source.expr",
                              "Graph.solve_from", "mimalloc", "Source.local_functions")):
        share = inclusive[name] / total
        y = 295 + i * 24
        print(f'<text x="420" y="{y}">{name}</text>')
        print(f'<rect x="620" y="{y-10}" width="{405*share:.1f}" height="10" fill="#437692"/>')
        print(f'<text x="852" y="{y}" text-anchor="end">{share:.1%}</text>')
print("</g></svg>")
