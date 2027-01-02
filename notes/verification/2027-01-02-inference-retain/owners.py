"""Identify direct owners from the logged answers. External targets remain opaque."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import sys
from stats import write, read


def scan(p):
    vertices=[]
    links=[]
    with (p/"verify.focus.events").open() as log:
        for line in log:
            op,*a=line.split()
            if op=="case":
                case=int(a[1])
                table={}
                owners=defaultdict(set)
                access=defaultdict(Counter)
            elif op=="vertex":
                step,visit,module,start,end,eligible=a
                key=(int(step),int(visit))
                assert key not in table
                entry=dict(case=case,step=key[0],visit=key[1],module=module,start=int(start),
                           end=int(end),eligible=int(eligible),choice=-1,
                           read=0,call=0,external_read=0,external_call=0)
                table[key]=entry
                vertices.append(entry)
            elif op=="edge":
                kind,k=a
                if kind in ("scheme","dictionary"):
                    owners[k].add(key)
                else:
                    assert kind in ("read","call")
                    access[key][kind,k]+=1
            elif op=="choice":
                s,v,c=map(int,a)
                assert table[s,v]["choice"]==-1
                table[s,v]["choice"]=c
            elif op=="done":
                for source,items in sorted(access.items()):
                    edges=Counter()
                    for (kind,k),n in items.items():
                        table[source][kind]+=n
                        if not owners[k]:
                            table[source]["external_"+kind]+=n
                        for target in owners[k]:
                            edges[kind,target]+=n
                    for (kind,target),n in sorted(edges.items()):
                        links.append(dict(case=case,step=source[0],visit=source[1],kind=kind,
                                          to_step=target[0],to_visit=target[1],n=n))
    write(p/"vertices.csv",vertices)
    write(p/"links.csv",links)


def reduce(p):
    vertices=read(p/"vertices.csv")
    links=read(p/"links.csv")
    out=[]
    assert {int(r["case"]) for r in vertices}=={1,3,4,5}
    for case in (1,3,4,5):
        nodes={(int(v["step"]),int(v["visit"])):v for v in vertices if int(v["case"])==case}
        edges=defaultdict(set)
        for r in links:
            if int(r["case"])==case:
                src=(int(r["step"]),int(r["visit"]))
                target=(int(r["to_step"]),int(r["to_visit"]))
                assert src in nodes and target in nodes
                edges[src,r["kind"]].add(target)
        def walk(roots,kinds):
            visited=roots.copy()
            todo=list(roots)
            while todo:
                v=todo.pop()
                for kind in kinds:
                    for w in edges[v,kind]:
                        if w not in visited:
                            visited.add(w)
                            todo.append(w)
            return visited
        hits={k for k,v in nodes.items() if int(v["choice"])==0}
        eligible={k for k,v in nodes.items() if int(v["eligible"])}
        assert hits <= eligible and len(hits)==(178 if case==5 else 385)
        for label,roots in (("hits",hits),("eligible",eligible)):
            both=walk(roots,("read","call"))
            out.append(dict(case=case,roots=label,answers=len(nodes),start=len(roots),
                            reads_only=len(walk(roots,("read",))),calls_only=len(walk(roots,("call",))),
                            marked=len(both),unmarked=len(nodes)-len(both),
                            **{k:sum(int(nodes[v][k]) for v in both)
                                for k in ("read","call","external_read","external_call")}))
    write(p/"reach.csv",out)


if __name__=="__main__":
    p=Path(sys.argv[1])
    if (p/"verify.focus.events").exists():
        scan(p)
    reduce(p)
