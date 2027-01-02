"""Python standard library answers to the everyday programming examples."""
import csv
from calendar import isleap
from collections import Counter
from itertools import accumulate, groupby, pairwise, product
from math import comb, factorial, gcd
from statistics import mean

answers = {

    # 文字列の分解と組み立て
    "text/initials": "".join(word[0] for word in "Ada Lovelace".split()),
    "text/trim_fields": "/".join(s.strip() for s in "tea , cocoa, milk ".split(",")),
    "text/suffix": "scores.csv".endswith(".csv"),
    "text/path": "log/today/rain.csv".rsplit("/", 1)[-1],
    "text/replace_first": "2027-01-02".replace("-", "/", 1),
    "text/mask": "*" * (len("AB123456") - 4) + "AB123456"[-4:],
    "text/accent": "e\u0301猫と犬".removeprefix("e\u0301"),
    "text/key_value": "query=a=b".partition("=")[2],
    "text/parse_sum": sum(int(s) for s in "7,?,12,-2".split(",") if s.removeprefix("-").isdigit()),
    "text/count_words": len("  red   blue red ".split()),

    # 整数と繰り返し計算
    "numbers/factorial": factorial(8),
    "numbers/triangular": list(accumulate(range(1, 11))),
    "numbers/divisors": [d for d in range(1, 37) if 36 % d == 0],
    "numbers/gcd": gcd(84, 30),
    "numbers/digit_sum": sum(map(int, "80423")),
    "numbers/leap_year": [y for y in [1900, 1996, 2000, 2023, 2024] if isleap(y)],
    "numbers/choose": comb(8, 3),
    "numbers/power": 2 ** 80,
    "numbers/clock": [7543 // 3600, (7543 // 60) % 60, 7543 % 60],
    "numbers/binary": int("101101", 2),

    # リストの選別と組み合わせ
    "sequences/length": [len([]), len([3, 3, 2, 1])],
    "sequences/filter": [x for x in [70, 30, 90, 70, 59] if x >= 60],
    "sequences/multiples": list(range(3, 15, 3)),
    "sequences/reverse": [102, 105, 108, 110, 114][::-1][:3],
    "sequences/enumerate": [i for i, n in enumerate([5, 0, 7, 0]) if n == 0],
    "sequences/zip": sum(p * n for p, n in zip([80, 120, 250], [2, 3])),
    "sequences/pairwise": [b - a for a, b in pairwise([2, 5, 3, 8])],
    "sequences/split_at": [10, 20, 30, 40, 50][2:] + [10, 20, 30, 40, 50][:2],
    "sequences/page": list(range(1, 9))[6:9],
    "sequences/prefix": "海辺の散歩"[:3],

    # 辞書、集合、レコード
    "records/unique": sorted(set([5, 2, 5, 3, 2])),
    "records/blacklist": [n for n in range(1, 7) if n not in {3, 5}],
    "records/inventory": sum({"tea": 120, "milk": 80}.get(s, 0) for s in ["tea", "water", "milk"]),
    "records/frequencies": [Counter([3, 2, 3, 1, 2, 3])[i] for i in range(1, 4)],
    "records/project": [r["rain"] for r in [{"day": 1, "rain": 2}, {"day": 2, "rain": 7}, {"day": 3, "rain": 0}]],
    "records/bill": sum(unit * qty for unit, qty in [(80, 3), (150, 2)]),
    "records/extrema": max([8, 10, 3, 11], key=lambda x: abs(x - mean([8, 10, 3, 11]))),
    "records/group": [[len(v), sum(v)] for v in ([12, 8], [6])],
    "records/sparse": [-1 if x is None else x for x in [4, None, 0, None]],
    "records/labels": "\n".join(f"{i}={name}" for i, name in enumerate(["sun", "moon"])),

    # 小さなアルゴリズム
    "algorithms/scan": list(accumulate([20, -3, 6, -9], initial=100))[1:],
    "algorithms/squares": [x * x for x in range(1, 13) if 10 <= x * x < 100],
    "algorithms/unique_runs": [k for k, group in groupby([1, 1, 2, 1, 3, 3, 3])],
    "algorithms/fib": sum(comb(11 - k, k) for k in range(6)),
    "algorithms/primes": [n for n in range(2, 31) if all(n % d for d in range(2, n))],
    "algorithms/polynomial": [2 * x**3 - 3 * x + 4 for x in [0, 2, 5]],
    "algorithms/adjacent_max": max(a + b for a, b in pairwise([6, 11, 4, 15, 17, 3])),
    "algorithms/cartesian": sum(a + b == 7 for a, b in product(range(1, 7), repeat=2)),
    "algorithms/flatten": [x for row in [[1, 2], [], [3], [4, 5]] for x in row],
    "algorithms/chunks": [list(range(1, 11))[i:i + 4] for i in range(0, 10, 4)],

    # 日常のデータ処理
    "workflows/csv": sum(float(row[1]) for row in csv.reader(["Mon,16", "Tue,9", "Wed,12"])),
    "workflows/coordinates": list(map(list, zip((1, 5), (7, 9), (3, 0)))),
    "workflows/durations": sum((b - a) * 60 for a, b in [(9, 12), (13, 17)]),
    "workflows/shipping": [max(0, 3000 - x) for x in [2250, 3000, 3410]],
    "workflows/days": list(accumulate([31, 29, 31, 30], initial=1))[:-1],
    "workflows/transpose": list(map(list, zip(*[[1, 2, 3], [4, 5, 6]]))),
    "workflows/weighted_score": float(mean([8] * 4 + [14] * 2)),
    "workflows/log_lines": "\n".join(f"{i}: {s}" for i, s in enumerate(["ok", "error disk", "ok", "error read"], 1) if s.startswith("error")),
    "workflows/unit_conversion": [(f - 32) * 5 / 9 for f in (32, 50, 68, 212)],
    "workflows/running_peak": [i + 1 for i, x in enumerate([2, 4, 4, 1, 5, 3]) if x > max([0] + [2, 4, 4, 1, 5, 3][:i])],

    # 添字と書記素
    "selection/letter": "yuami"[1],
    "selection/graphemes": "".join(["が", "👩‍🚀", "湯"][1::-1]),
    "selection/abbreviate": "温泉めぐり"[:3] + "…",
    "selection/rotate": "水金地火木"[-1] + "水金地火木"[:-1],
    "selection/replicate": " ".join(["do", "re", "mi"][i] for i in [2, 1, 0, 1, 2, 2, 2]),
    "selection/active": "/".join(s for s, keep in zip(["red", "green", "blue"], [True, False, True]) if keep),
    "selection/empty": len([[8, 13, 21][i] for i in []]),
    "selection/rows": [[[1, 2], [3, 4], [5, 6]][i] for i in [2, 0, 2]],
    "selection/ratings": ", ".join(s for s, n in zip(["Aki", "Yuki", "Haru"], [72, 59, 80]) if n >= 60),
    "selection/pick_records": [[{"rain":2}, {"rain":7}, {"rain":0}][i]["rain"] for i in [1, 0]],
}
