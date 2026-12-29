import subprocess,tempfile,pathlib,json,sys,os
g=pathlib.Path(sys.argv[1]).resolve()
bad=[
 ('our local function', "our f()={my $n=0;&n.add 1}\nsay: f()", '1'),
 ('plain ref', "my $n=0\n&n.add 1", '1'),
 ('right ref', "my $n=0\n1.add &n", '&n'),
 ('c call', "my $n=0\n&n.add(1)", '(1)'),
 ('colon', "my $n=0\n&n.add: 1", ': 1'),
 ('empty c call', "my $n=0\n&n.add()", '()'),
 ('complex arg', "my $n=0\n&n.add (1+2)", '(1+2)'),
 ('boolean arg', "my $n=0\n&n.add true", 'true'),
 ('alias', "my $n=0\nmy r = &n\nr.add 1", '1'),
 ('grouped', "my $n=0\n(&n).add 1", '1'),
 ('comment', "my $n=0\n&n.add /*foo*/ 1", '1'),
 ('sub', "my $n=0\n&n.sub 1", '1'),
 ('eq', "my $n=0\n&n.eq 1", '1'),
 ('mul-right', "my $n=0\n1.mul &n", '&n'),
 ('div', "my $n=0\n&n.div 1", '1'),
 ('protected spec',"my $n = 0\n&n.get                 // ref の method。単位値を受け取る関数\n$n.add 1               // 中身の int の method\n&n.add 1               // エラー: ref に add は無い（ref _ int に特化した add を定義すれば別）\n",'1'),
]
controls=[
 ("my $n=0\n$n.add 1", 'valid value method'),
 ("my $n=0\n&n.get()", 'valid ref get'),
 ("my $n=0\nmy read = &n.get\n&n = 2\nsay: read()", 'valid first class ref'),
 ("struct point {x:int} with:\n    pub p.add b = p.x + b\nmy x=point {x:2}\nsay: x.add 3", 'valid nominal method'),
 ("cast(x:str): int=4\nsay: (3).add \"x\"", 'valid cast'),
 ("my $n=0\n&n + 1", 'infix'),
 ("(1).add true", 'other method'),
 ("my $n=0\n&n.get 1", 'non arithmetic'),
 ("my $n=0\n&n.add(1,2)", 'stronger shape'),
 ("my $n=0\nmy f = &n.add\nf 1", 'first class arithmetic'),
 ("my $n=0\n(1 as bool,&n.add 1)", 'cast and ref conflict'),
 ("my $n=0\n(&n.add 1,1 as bool)", 'reversed cast and ref conflict'),
 ("my $n=0\n{a:1 as str,b:&n.add 1}", 'record with distinct cast conflict'),
 ("my $n=0\nif true: (1 as bool) else: &n.add 1", 'conditional with distinct cast conflict'),
]
results=[]
def call(bin,src,flags,linked=False):
 with tempfile.TemporaryDirectory(prefix="span-check-") as d:
  p=pathlib.Path(d); owner='model.yu' if linked else 'main.yu'; (p/owner).write_text(src+'\n')
  if linked:(p/'main.yu').write_text('mod model;\nsay 3\n')
  a=subprocess.run([str(bin),*flags,'main.yu'],cwd=p,capture_output=True,text=True,timeout=30,env={**os.environ,'YULANG_CACHE':'off','YULANG_OFFLINE':'1'})
  return {'rc':a.returncode,'out':a.stdout,'err':a.stderr.replace(str(p)+os.sep,'')}
for label,src,needle in bad:
 flags=['check','--types-full']; a=call(g/'base-yulang',src,flags);b=call(g/'candidate-yulang',src,flags)
 # Comments after protected span may include digit 1? comment has no 1 except int.
 pos=src.rindex(needle);start=len(src[:pos].encode());end=start+len(needle.encode());expected=f'main.yu:{start}..{end}: InconsistentTypes'
 good=b['rc']==1 and b['err'].splitlines()[:1]==[expected]
 results.append(dict(label=label,source=src,expected=expected,base=a,candidate=b,pass_=good))
for src,label in controls:
 for f in (['check','--types-full'],['run','--print-roots']):
  a=call(g/'base-yulang',src,f);b=call(g/'candidate-yulang',src,f)
  results.append(dict(label=label,source=src,flags=f,base=a,candidate=b,pass_=a==b))
(g/'span-paired.json').write_text(json.dumps(results,ensure_ascii=False,indent=2))
for x in results: print(x['pass_'],x['label'], x['base']['err'].splitlines()[:1], x['candidate']['err'].splitlines()[:1])
print('pass',sum(x['pass_'] for x in results),'total',len(results))
raise SystemExit(0 if all(x['pass_'] for x in results) else 1)
