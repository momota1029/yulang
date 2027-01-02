"""Read instrumented check_at stderr. Count solver entries, not unique syntax."""
import ast
import sys

data = {}
key = None
for line in sys.stdin:
    if line.startswith("CASE "):
        _, p, i = line.split()
        key = int(p), int(i)
        assert key not in data
        data[key] = [0] * 39
    elif key and line.startswith("GRAPH "):
        data[key][0] += 1
        for j, x in enumerate(ast.literal_eval(line[6:]), 1):
            data[key][j] += x
    elif key and line.startswith("REST "):
        _, n, left, tail = line.split(maxsplit=3)
        rest, reasons = tail.split("] ", 1)
        selected, constants, simple, cold = ast.literal_eval(rest + "]")
        reasons = ast.literal_eval(reasons)
        data[key][29] += 1
        stats = [int(n), int(left), selected, constants, simple, cold,
                 "domain_or_rows" in reasons, "nontrivial_output" in reasons, "captures" in reasons]
        for j, x in enumerate(stats, 30):
            data[key][j] += x
    elif key and line.startswith("NAMED "):
        _, w, ok, sent, values = line.split(maxsplit=4)
        w, ok, sent = int(w), int(ok), int(sent)
        dots, fields, methods, other, excluded, selected = ast.literal_eval(values)
        assert fields + methods + other + excluded == dots
        partial = int(0 < selected < w and dots == fields)
        stats = [1, w, dots, fields, methods, other, excluded, partial, partial * (w - selected),
                 partial * (1 - sent), partial * ok, partial * ok * (1 - sent)]
        for j, x in enumerate(stats, 17):
            data[key][j] += x
    elif key and line.startswith("READ "):
        _, width, index = line.split()
        data[key][15] += 1
        data[key][16] += int(width)
print("pass,case,graphs,calls,numeric,records,record_reads,tuples,fields,reopened,schemes,partial,other_fields,no_flow,matched,plain,plain_no_flow,emit_reads,emit_width,named,width,dots,reads,methods,unknown,excluded,subset,unused,subset_no_flow,simple,simple_no_flow,located,wanted,rest,wanted_flat,wanted_const,rest_flat,rest_const,context,structural,captures")
for p in (1, 2):
    for i in [*range(45), "corpus"]:
        line = data[p, i] if i != "corpus" else [sum(xs) for xs in zip(*(data[p, j] for j in range(43)))]
        print(p, i, *line, sep=",")
