"""Extract paired samples and compare stage sums from run.sh."""
from pathlib import Path
from statistics import median
import json
import os

out = Path(os.environ['OUT'])
groups = [
    ('組版', 0, 1), ('通常14本', 1, 15), ('2引数', 15, 16), ('分岐ありレコード', 16, 17),
    ('例21', 17, 18), ('例22', 18, 19), ('分岐なしレコード', 19, 20), ('8項目参照', 20, 21),
]
header = 'bytes compile_ns vm_ns control_words total_ns compile_cpu_ns front seed align split closure width values prepares'.split()


def extract(label):
    lines = (out / f'{label}.txt').read_text().splitlines()[1:]
    assert len(lines) == 42
    rows = []
    for log, timings in zip(lines[::2], lines[1::2]):
        phase = json.loads(log[1:])
        times = list(map(int, timings.split()[1:]))
        assert sum(phase['ns']) == times[1]
        rows.append(times + phase['ns'] + [phase['calls'][1]])
    return {name: dict(zip(header, map(sum, zip(*rows[i:j])), strict=True)) for name, i, j in groups}


def describe(v):
    return f'{median(v):.3f}（{min(v):.3f}〜{max(v):.3f}）'


def summarize(key):
    result = []
    for name, _, _ in groups:
        def measure(label):
            r = data[label][name]
            return sum(r[k] for k in key.split()) / 1e6
        b, t = [[measure(v + str(i)) for i in (1,2,3)] for v in 'bt']
        diff = [(y/x-1)*100 for x,y in zip(b,t)]
        result.append(f'| {name} | {describe(b)} | {describe(t)} | {median(diff):+.1f}%（{min(diff):+.1f}〜{max(diff):+.1f}） |')
    return '\n'.join(result) + '\n'


data = {f'{v}{i}': extract(f'{v}{i}') for v in 'bt' for i in range(4)}
with (out / 'samples.tsv').open('w') as f:
    print('version', 'pair', 'input', *header, sep='\t', file=f)
    for name, _, _ in groups:
        for v in 'bt':
            for i in (1,2,3):
                row = data[f'{v}{i}'][name]
                assert all(row[k] == data['b0'][name][k] for k in ['bytes','control_words','prepares'])
                print(v, i, name, *row.values(), sep='\t', file=f)
for file, key in [('seed-width','seed width'),('prepare','seed align split closure width'),('cpu','compile_cpu_ns'),('wall','compile_ns')]:
    (out / f'{file}.md').write_text(summarize(key))
