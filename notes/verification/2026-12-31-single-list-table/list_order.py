"""Generate standalone Yuami inputs. Usage: python3 list_order.py OUT_DIR

Each scenario evaluates both branches using small, nonempty lists. Variants
change the number of plain function applications before the first source,
between the sources, and before the read. All three markers stay live.
"""
import argparse
from pathlib import Path


# No extra calls, matched counts at different positions, and mixed offsets.
OFFSETS = (
    (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (3, 0, 0), (0, 3, 0), (0, 0, 3), (1, 1, 1),
    (2, 5, 1), (7, 1, 3),
)


def mark(n):
    return "pass (" * n + "0" + ")" * n


def scenarios():
    # An identity call gives the join an alias, so the first syntactic scan
    # does not immediately know that both alternatives are sequences.
    for kind, typ, args, leaf, other, invalid in (
        ("scalar", "int", "[[2]] [[4]]", "got[0]", "[7]", "true"),
        ("pair", "(int,int)", "[[(2,3)]] [[(4,5)]]", "got[0].1",
         "[(7,8)]", "(1,2,3)"),
        ("nested", "(list int)", "[[[2]]] [[[4]]]", "got[0][0]", "[[7]]", "true"),
    ):
        header = f"(xs:list _) (ys:list (list {typ}))"
        left, right = "pass xs", "pass ys"
        join = "my merged = if b: left else: right"
        read = "my got = merged[0]"
        for tag, body in (
            ("read", [join, read, leaf]),
            ("reverse", ["my merged = if b: right else: left", read, leaf]),
            ("join", [join, read, f"my again = if b: got else: {other}", "again[0]"]),
            ("option", ["my merged = case (if b: just left else: nil): just row -> row, nil -> right",
                        read, leaf]),
            ("reject", [join, read, f"my bad:list {typ} = got + [{invalid}]", "bad[0]"]),
        ):
            yield f"{kind}_{tag}", header, args, left, right, body

    for tag, left, right, body in (
        ("fresh", "pass [x]", "pass [[4]]", ["my row = both[0]", "row[0]"]),
        ("append", "pass [x]", "pass [[4]]", ["my row = (both + [[8]])[0]", "row[0]"]),
        ("index", "[[x]][0]", "[[[4]]][0]", ["my row = both[0]", "row[0]"]),
        ("relay", "pass [x]", "pass [[4]]", ["my row = both[0]", "my ys = if b: row else: [8]", "ys[0]"]),
        ("mixed", "pass [x]", "pass [[4]]", ["my row = both[0]", "my ys = if b: [8] else: row", "ys[0]"]),
        ("payload", "pass [x]", "pass [[4]]", ["my row = both[0]", "my ys = [just row,just [1]]", "case ys[0]: just t -> t[0], nil -> 0"]),
        ("width", "pass [x]", "pass [[4]]", ["my got = both[0]", "my bad:list (int,int) = got", "bad[0]"]),
    ):
        yield f"open_{tag}", "x", "[2]", left, right, ["my both = if b: left else: right", *body]

    # Two independent positive any paths compete with concrete sibling
    # fields. Observe ordinary fields as well as illegal uses of any.
    for kind, left, right, valid, invalid in (
        ("fields", "if b: (v,4) else: (false,5)",
         'if b: {d:v,n:7} else: {d:"x",n:8}', "(left.1,right.n)", "right.d[0]"),
        ("nested", "if b: ((v,2),4) else: ((false,3),5)",
         "if b: {p:(3,v),n:7} else: {p:(5,true),n:8}",
         "(left.0.1,right.p.0)", "left.0.0.1"),
        ("literal", "[(v,3),(false,5)]", '[{n:1,d:"x"},{n:2,d:v}]',
         "(left[0].1,right[1].n)", "right[1].d.n"),
        ("option", "if b: just (v,1) else: just (true,2)",
         "if b: just (3,v) else: just (4,false)",
         "case left: just row -> (row.1,right), nil -> (0,right)",
         "case right: just row -> row.1[0], nil -> 0"),
    ):
        for name, result in (("read", valid), ("reject", invalid)):
            yield f"any_{kind}_{name}", "(v:any)", "17", left, right, [result]


def sources():
    for tag, header, args, left, right, body in scenarios():
        for a, b, c in OFFSETS:
            stmts = [
                f"my start = {mark(a)}",
                f"my left = {left}",
                f"my middle = {mark(b)}",
                f"my right = {right}",
                f"my endmark = {mark(c)}",
                *body[:-1],
                "my answer = " + body[-1],
                "(answer,start,middle,endmark)",
            ]
            text = (
                "our pass x = x\n"
                f"pub probe (b:bool) {header} =\n"
                + "".join(f"    {line}\n" for line in stmts)
                + f"say: probe true {args}\nsay: probe false {args}\n"
            )
            yield f"order_{tag}_{a}{b}{c}.yu", text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out_dir", type=Path)
    out = parser.parse_args().out_dir
    files = list(sources())
    if len({name for name, _ in files}) != len(files) or len({text for _, text in files}) != len(files):
        raise ValueError("duplicate name or source")
    out.mkdir(parents=True, exist_ok=True)
    for name, text in files:
        (out / name).write_text(text, encoding="utf-8")
    print(f"{len(files)} sources in {out}")


if __name__ == "__main__":
    main()
