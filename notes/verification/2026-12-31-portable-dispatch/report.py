"""Summarize ratios for each independent comparison without pooling runtimes."""
from pathlib import Path
from statistics import geometric_mean
import sys


def ratios(path):
    result = {}
    for row in path.read_text().splitlines()[1:]:
        fields = row.split()
        if len(fields) >= 6:
            if fields[0] in result:
                raise ValueError(fields[0])
            result[fields[0]] = float(fields[3])
    return result


if __name__ == '__main__':
    root = Path(sys.argv[1])
    print('mode', 'suite', 'case', 'forward', 'reverse', 'third', sep='\t')
    for mode in ('jit', 'plain'):
        for suite, count in [('paths',12), ('first',12), ('warm',26), ('cold',26),
                             ('branches',8), ('dense',10), ('daily',16)]:
            order = ['.', 'second']
            if suite not in ('branches', 'daily'):
                order.append('third')
            data = [ratios(root / mode / sub / (suite + '.txt')) for sub in order]
            if len(data[0]) != count or any(d.keys() != data[0].keys() for d in data):
                raise ValueError((mode, suite))

            def emit(name, values):
                columns = [f'{x:.4f}' for x in values]
                if len(columns) == 2:
                    columns.append('-')
                print(mode, suite, name, *columns, sep='\t')

            emit('geomean', [geometric_mean(d.values()) for d in data])
            for case in data[0]:
                emit(case, [d[case] for d in data])
