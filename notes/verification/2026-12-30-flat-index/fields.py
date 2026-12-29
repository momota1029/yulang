"""Represent products as columns and sum the key column once per pass."""
from time import perf_counter_ns
import numpy as np

def compute():
    i = np.arange(1536,dtype=np.int64)
    items = dict(position=(i,i+1),key=i+1,name=np.full(len(i),"a"),
                 more=(i,i+2,i,i+3),tail=(i,i+4,i,i+5))
    total = 0
    for _ in range(32):
        total += items["key"].sum()
    return total

for trial in range(16):
    start = perf_counter_ns()
    v = compute()
    ns = perf_counter_ns()-start
    print(trial, ns, v, sep="\t")
