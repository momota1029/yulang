"""Map nested body counters to source lines. Never sum inclusive time."""
import argparse
from pathlib import Path
import collections

def norm(x):
    return " ".join(x.split())

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('lib', type=Path)
    cli.add_argument('file', type=Path)
    args = cli.parse_args()
    sources = [(f.relative_to(args.lib), f.read_bytes()) for f in args.lib.rglob("*.yu")]
    rows = []
    for line in args.file.read_text().splitlines():
        if not line.startswith("visit\t"):
            continue
        _,tag,n,ns,count,done,span,sample = line.split('\t',7)
        if tag != "function":
            continue
        lo,hi = [int(x) for x in span.split('..')]
        def matches(b):
            return hi<=len(b) and norm(b[lo:hi].decode(errors='replace')).startswith(norm(sample))
        items = [(f,b) for f,b in sources if matches(b)]
        name = str(span)
        if len(items)==1:
            file,b = items[0]
            start = b[:lo].count(b'\n')+1
            lines=b.splitlines()
            position=start-1
            while position>0 and not lines[position].startswith((b'my ',b'pub ')):
                position-=1
            name=f"{file}:{position+1} " + lines[position].decode().split('=')[0].strip()[:64]
        rows.append((int(count),int(n),round(int(ns)/1e6,2),name,norm(sample)[:47]))
    print("# steps\tcalls\ttime_ms\tbody\texcerpt")
    for row in sorted(rows,reverse=True):
        print("\t".join(map(str,row)).rstrip())

if __name__=="__main__":
    main()
