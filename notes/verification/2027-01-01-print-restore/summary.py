from pathlib import Path
from statistics import median
import csv,sys
with Path(sys.argv[1]).open() as file:
    rows = list(csv.DictReader(file))
assert len(rows) in (16,48,64)
def ms(g):
    values = [int(r['wall_ns'])/1e6 for r in g]
    return f"{median(values):.2f} ({min(values):.2f}〜{max(values):.2f})"
def field(g,k='wall_ns'):
    return median(int(r[k]) for r in g)
for case in ['paper','math']:
    for mode, caption in [('cold','初回保存'),('same','再起動'),('edit','改題')]:
        both = [r for r in rows if r['case']==case and r['trial']!='0' and r['mode']==mode]
        if not both:continue
        assert len({r["pdf_sha256"] for r in both})==1
        a,b=([r for r in both if r['version']==v] for v in ['before','after'])
        assert len(a)==len(b)==3
        assert len({r['cache_bytes'] for r in a})==len({r['cache_bytes'] for r in b})==1
        extra = " | ".join(f"{field(a,k)/unit:.1f} → {field(b,k)/unit:.1f}" for k,unit in [('cpu_ns',1e6),('rss_kib',1024)])
        print(f"| {case} | {caption} | {ms(a)} | {ms(b)} | {(1-field(b)/field(a))*100:.1f}% | {extra} |")
    for engine in ['typst','pdflatex']:
        g=[r for r in rows if r['case']==case and r['trial']!='0' and r['version']==engine]
        if g:print(f"| {case} | {engine} | {ms(g)} | {g[0]['pages']} |")
    print(case,'cache',[(v, next(r['cache_bytes'] for r in rows if r['case']==case and r['version']==v)) for v in ['before','after']])
