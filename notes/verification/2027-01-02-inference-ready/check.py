"""Small synthetic checks, independent of compiler builds."""
from itertools import product
from random import Random

from model import blocks, dag, estimate, prefix, ahead, rolling
from read import Entry, Wave
from extract import sequence
from collections import Counter


def job(t=1, deps=(), hits=(), misses=(), ok=True, part=0):
    return dict(t=t, size=1, plain=1, blocked=10000, opaque=0, pre=1, good=ok, part=part, deps=set(deps),
                positive=set(hits), negative=set(misses))


single = [job()]
assert not list(blocks(single,32,False))
assert dag(single,"t", True) == (1,0,0)
wide = [job() for _ in range(32)]
deep = [job(deps=[i-1] if i else []) for i in range(32)]
assert dag(deep,"t",True) == (1,0,0)
assert dag(wide,"t",True) == (32,16,16)
assert estimate(wide,"t")["gain"] == 16
assert not estimate(deep,"t")
late = [job(3),job(2,hits=[0])]
assert dag(late,"t",False) == (2,2,2)
assert dag(late,"t",True) == (1,0,0)
assert estimate(late,"t")["gain"] == -3
assert not estimate(late,"t",oracle=True)
assert not estimate([job(),job(part=1)],"t")
assert estimate([job(),job(ok=False)],"t")["failed"] == 1
miss = [job(misses=[1]),job()]
assert dag(miss,"t",True) == (1,0,0)
assert estimate(miss,"t",oracle=True)["gain"] == 1

# The first entry observes an empty cell, later filled by the second.
# The third depends on that publication without a lexical edge.
entries = [Entry((i,), status="collect", exported=1, pre=1, post=1,
                 portable=1) for i in range(3)]
entries[0].misses.add(1)
entries[2].reads.add(1)
w = Wave((0,)*5, [1]*3, [set()]*3, [set()]*3, set(), entries)
counts = Counter()
jobs = sequence(w,counts,False)
assert jobs[0]["negative"] == {1} and jobs[2]["positive"] == {1}
assert counts["start_ready"] == 3 and counts["reads_ready"] == 2

rng = Random(37)
for _ in range(240):
    n = rng.randrange(2, 15)
    sample = [job(rng.randrange(1,60)) for i in range(n)]
    for i in range(n):
        for j in range(i):
            kind = rng.randrange(8)
            if kind == 0:
                sample[i]["deps"].add(j)
            elif kind == 1:
                sample[i]["positive"].add(j)
            elif kind == 2:
                sample[j]["negative"].add(i)
    serial = sum(j["t"] for j in sample)
    for strategy in (ahead, rolling):
        counts = strategy(sample, "t")
        assert 2 * counts["gain"] <= serial
        assert counts["sent"] <= n
        assert 0 <= counts["waste"] <= counts["sent_ns"] <= serial
    for observed in (False,True):
        width, gain, bound = dag(sample,"t",observed)
        assert 1 <= width <= n and 0 <= gain <= bound
    for limit, by_size in product((2,5,32),(False,True)):
        packs = list(blocks(sample,limit,True))
        rounds = list(range(n))
        for lo,hi in packs:
            assert 2 <= hi-lo <= limit
            rounds[lo:hi] = [lo]*(hi-lo)
        for i,row in enumerate(sample):
            assert all(rounds[j] < rounds[i] for j in row["positive"] | row["deps"])
            assert all(rounds[j] >= rounds[i] for j in row["negative"])
        counts = estimate(sample,"t",limit,True,by_size)
        assert counts["blocks"] == len(packs)
        assert 0 <= 2*counts["gain"] <= counts["sent_ns"]

# Separate private snapshots can see publications on their own lane.
assert prefix(wide,"t")["gain"] == 16
assert prefix(deep,"t")["sent"] == 0
assert prefix(late,"t")["gain"] == 0
assert prefix([job(),job(),job(),job(ok=False)],"t")["gain"] == 1
assert prefix([job(),job(deps=[0]),job(),job(deps=[2])],"t")["gain"] == 2
assert prefix([job(),job(),job(),job(hits=[0])],"t")["waste"] == 1
assert prefix([job(),job(part=1)],"t")["sent"] == 0

for strategy in (rolling, ahead):
    assert strategy(deep, "t")["sent"] == 0
    assert strategy([job(),job(part=1)], "t")["sent"] == 0
    assert strategy(late,"t")["conflicts"] == 1
    assert strategy(late,"t")["gain"] == 0
    assert strategy(miss,"t")["gain"] == 1
    assert strategy([job(1),job(10,ok=False)],"t")["gain"] == -9
    assert strategy(wide,"t")["gain"] == 16
# A fresh snapshot after job 0 publishes allows starting job 2 during 1.
assert rolling([job(),job(deps=[0]),job(deps=[0])],"t")["gain"] == 1
assert not rolling(wide,"t",minimum=128)["sent"]
assert rolling([job(),job(),job()],"t",throttle=True,warm=True)["gain"] == 1
