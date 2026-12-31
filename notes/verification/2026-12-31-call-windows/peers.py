"""Compare persistent search trees, account records and one growing array."""
from collections import namedtuple
import csv
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

Account = namedtuple('Account', 'id balance count')


def bank():
    rows = [Account(i, 1000, 0) for i in range(100)]
    for k in range(5000):
        i, j, m = 37*k % 100, (61*k+1) % 100, k % 50
        p, q = rows[i], rows[j]
        if p.balance >= m and i != j:
            rows[i] = Account(i, p.balance-m, p.count+1)
            rows[j] = Account(j, q.balance+m, q.count+1)
    return sum(x.id*x.balance + x.count for x in rows)


def insert(t, k):
    if t is None:
        return (None, k, None)
    left, v, right = t
    if k < v:
        return (insert(left, k), v, right)
    if k > v:
        return (left, v, insert(right, k))
    return t


def walk(t, h):
    return h if t is None else walk(t[2], (walk(t[0], h)*31+t[1]) % 1000003)


def bst():
    t = None
    for i in range(2000):
        t = insert(t, i*7919 % 10007)
    return walk(t, 7)


def add(xs, i):
    xs.append(i)
    return xs


def helper():
    xs = []
    for i in range(4096):
        xs = add(xs, i)
        xs.append(i+1)
    return len(xs) + xs[0] + xs[1] + xs[8190] + xs[8191]


def run(session):
    for f, expected in ((helper, 16384), (bst, 15524), (bank, 5170300)):
        for i in range(112):
            start = perf_counter_ns()
            value = f()
            elapsed = perf_counter_ns()-start
            assert value == expected
            print("Python", f.__name__, session, i, elapsed, sep=',')


def summary(file):
    with file.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 2*3*3*112
    print("engine case ms min_ms max_ms")
    for host in ('Python', 'Node'):
        for name in ('helper', 'bst', 'bank'):
            trials = []
            for s in range(3):
                group = [r for r in rows if r['engine'] == host and r['case'] == name
                         and int(r['session']) == s]
                assert [int(r['round']) for r in group] == list(range(112))
                ns = [int(r['ns']) for r in group]
                trials.append(median(median(ns[i:i+16]) for i in range(16, 112, 16)))
            print(host, name, *(round(v(trials)/1e6, 6) for v in (median, min, max)))


if __name__ == '__main__':
    arg = sys.argv[1]
    run(int(arg)) if arg.isdigit() else summary(Path(arg))
