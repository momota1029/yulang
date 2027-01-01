"""Read the ordered event stream. Each C is charged exactly once, even when nested."""
import sys, gzip
from collections import Counter, defaultdict
from types import SimpleNamespace
guard = set("arithmetic orders elements result_requirements higher constructor_demands error_lifts live_variables pure_rows callback_sources fresh_callbacks scalar_bindings stored captures weak_names value_record_presence displays forwarding saved has_origins template".split())
structure=set("list prod enum packed".split())
dictionary=set("arithmetic orders elements displays".split())
stack, cs, globals_ = [], [], []
bycost={}
with gzip.open(sys.argv[1], 'rt') as lines:
    for line in lines:
        a = line.split()
        op = a[0]
        if op=='A':
            assert not stack
            name=a[1]
            cur = Counter()
            globals_.append(cur)
        if op=='E':
            _,cur=stack.pop()
            continue
        if op in ('A','G','B','C'):
            stack.append((op,cur))
            if op=='C':
                cur=Counter()
                cs.append(SimpleNamespace(name=name, site=int(a[1]), n=int(a[2]), local=int(a[3]), cost=cur, qs=[]))
                bycost[id(cur)]=cs[-1]
        if op=='Q':
            assert stack[-1][0]=='C' and bycost[id(cur)].cost is cur
            args=line.strip().split(maxsplit=9)
            site,root,start,end,arity,params=map(int,args[1:7])
            bycost[id(cur)].qs.append((site,(root,start,end),arity,params,set(args[7].split(',')),args[8],args[9] if len(args)>9 else ''))
        if op=='U':
            op+=a[1]
        cur[op]+=1
        if op in ('N','K','S','B'):
            cur[op+'size']+=int(a[1])
assert not stack and len(globals_)==43
counts=defaultdict(Counter)
roots=defaultdict(list)
keys=defaultdict(list)
seen=set()
global_sites=set()
for g in globals_:
    counts['global'].update(g)
    counts['total'].update(g)
for c in cs:
    costs=c.cost
    def emit(label):
        counts[label].update(costs)
    emit('total')
    if not costs['U1']:
        emit('no_export')
        continue
    assert len(c.qs)==c.n and c.site == c.qs[0][0]
    emit('success')
    key=(c.name,c.site)
    emit('repeat' if key in seen else 'first')
    seen.add(key)
    keys[key].append(c)
    rid=tuple(q[1] for q in c.qs)
    emit('root-repeat' if rid in roots else 'root-first')
    roots[rid].append(c)
    node_ids=tuple(q[0] for q in c.qs)
    new_node=node_ids not in global_sites
    emit('node-first' if new_node else 'node-repeat')
    if not new_node and len(keys[key])==1: emit('node-previous-input')
    global_sites.add(node_ids)
    if c.n>1:
        emit('mutual')
        continue
    _, _, arity, params, f, kind, text = c.qs[0]
    def check(label,cond):
        if cond: emit(label)
    for flag in sorted(f): emit('flag.'+flag)
    arr=arity>0
    scalar=arr and 'scalar' in f
    pure=scalar and 'row' not in f and 'named' not in f
    clean=pure and not (f & guard)
    minimal=clean and 'layout' in f
    bare=not c.local and params==arity and not f.intersection('rec binder forms annot receiver casts sel'.split())
    check('rec', 'rec' in f)
    check('local' ,c.local)
    check('arrow',arr)
    check('closed_header_arrow',arr and 'open' not in f)
    check('scalar',scalar)
    check('scalar.row_free',scalar and 'row' not in f)
    check('scalar.row_free.clean',scalar and 'row' not in f and not f&guard)
    check('scalar.pure',pure)
    check('scalar.pure.clean',clean)
    check('scalar.pure.clean.fixed',clean and 'fixed' in f)
    check('scalar.pure.clean.diag',clean and 'demand' in f)
    check('scalar.pure.clean.dispatch',clean and 'dispatch' in f)
    check('scalar.pure.clean.both',clean and 'dispatch' in f and 'demand' in f)
    check('scalar.pure.clean.atomic',clean and 'atomic' in f)
    check('scalar.pure.clean.annot',clean and 'annot' in f)
    check('scalar.pure.clean.no_extras',clean and not f.intersection({'demand','dispatch'}))
    check('scalar.pure.layout' ,pure and 'layout' in f)
    check('scalar.pure.clean.layout',minimal)
    relaxed=not c.local and params==arity and not f.intersection('rec forms annot receiver casts sel'.split())
    check('scalar.pure.clean.layout.relaxed',minimal and relaxed)
    check('scalar.pure.clean.layout.relaxed.fixed',minimal and relaxed and 'fixed' in f)
    check('scalar.pure.clean.layout.relaxed.simple',minimal and relaxed and 'other' not in f)
    check('scalar.pure.clean.layout.bare',minimal and bare)
    check('node-previous-input.minimal',minimal and not new_node and len(keys[key])==1)
    check('node-previous-input.structure',f&structure and not new_node and len(keys[key])==1)
    if minimal:
        for flag in sorted(f): emit('minimal.'+flag)
        emit('minimal.kind.'+kind)
    if c.name in ('stationarity','regression','pcatools'):
        emit('large3')
        if minimal: emit('large3.minimal')
        if minimal and bare: emit('large3.bare')
        if f&structure: emit('large3.structure')
    if c.name=='calls':
        emit('calls')
        if minimal and bare: emit('calls.bare')
    if key in keys and len(keys[key])>1:
        if minimal: emit('repeat.minimal')
        if f&structure: emit('repeat.structure')
        if c.local: emit('repeat.local')
    if len(roots[rid])>1:
        if minimal: emit('root-repeat.minimal')
        if f&structure: emit('root-repeat.structure')
    check('scalar.pure.clean.layout.bare.no_demands_dispatch',minimal and bare and not f.intersection({'demand','dispatch'}))
    check('scalar.pure.clean.layout.bare.atomic',minimal and bare and 'atomic' in f)
    check('scalar.pure.clean.layout.bare.simple',minimal and bare and 'other' not in f)
    check('scalar.pure.clean.layout.bare.not_top3',minimal and bare and c.name not in ('stationarity','regression','pcatools'))
    check('scalar.pure.arithmetic',pure and 'arithmetic' in f)
    simple_arith=pure and f&guard=={'arithmetic'} and 'complex' not in f
    check('scalar.pure.arithmetic_only',simple_arith)
    check('scalar.pure.arithmetic_only.bare',simple_arith and bare)
    check('scalar.pure.dict_only',pure and f&dictionary and not f&(guard-dictionary))
    check('structure',f&structure)
    check('structure.clean',f&structure and not f&guard)
    if f&structure and not f&guard:
        plain='row' not in f and 'named' not in f
        first_order=plain and not f.intersection({'nested','union','packed','top'})
        check('structure.clean.row_free',plain)
        check('structure.clean.first_order',first_order)
        check('structure.clean.first_order.not_rec_local',first_order and not c.local and 'rec' not in f)
        check('structure.clean.first_order.just_list',first_order and f&structure=={'list'})
        check('structure.clean.first_order.list_product',first_order and not f.intersection({'enum'}))
        check('structure.clean.first_order.list_product.bare',first_order and 'enum' not in f and bare)
        check('structure.clean.first_order.list_product.relaxed',first_order and 'enum' not in f and relaxed)
        check('structure.clean.first_order.list_product.no_demand',first_order and 'enum' not in f and 'demand' not in f)
    check('structure.list_only',f&structure=={'list'})
    check('structure.dictionary',f&structure and f&dictionary)
    check('dictionary',f&dictionary)
    check('symbolic_body',costs['Y'])
    label = ('structure' if f&structure else 'nonarrow' if not arr else 'non_scalar' if not scalar else 'row' if not pure else 'clean' if clean else 'arith_only' if simple_arith else 'dict' if f&dictionary else 'misc')
    emit('exclusive.'+label)
    if costs['Y']: emit('y.'+label)
    if minimal and bare:
        for flag in sorted(f): emit('bare.'+flag)
        emit('input.'+c.name)
columns='C Q P R I B S K N Ksize Y'.split()
print('scope',*columns)
for name,cost in counts.items():
    print(name,*(cost[k] for k in columns))
for label,groups in [('per-input',keys),('texts',roots)]:
    print(label,'groups',len(groups), 'repeat_groups',sum(len(cs)>1 for cs in groups.values()))
