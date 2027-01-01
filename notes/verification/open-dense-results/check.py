import subprocess as s,sys,json,pathlib
bin,out=sys.argv[1:]
cases=[]
def add(w,name,src):cases.append((w,name,src))
for n,val,bad,body in [('vec','vec [3,4]','mat [[3,4]]','[3,4]'),('mat','mat [[],[]]','vec [3,4]','[[3,4]]')]:
 for k,ret in [('named',f"{n} 'a"),('hole',f'{n} _'),('group',f"({n} ('a))"),('row',f"[] {n} 'a"),('row group',f"[] ({n} 'a)")]:
  add(1,n+' '+k,f"our echo(x:{n} 'a):{ret}=x\nsay:echo({val})")
 add(1,n+' tuple',f"our dup(x:{n} 'a):({n} 'a,{n} 'a)=(x,x)\nsay:dup({val})")
 add(1,n+' same twice',f"our echo(x:{n} 'a):{n} 'a=x\nsay:echo({n} "+("[1]" if n=="vec" else "[[1]]")+")\nsay:echo("+n+(" [0.5])" if n=="vec" else " [[0.5]])"))
 for k,value in [('wrong dense head',bad),('plain list',body),('scalar','true')]:
  add(0,n+' '+k,f"our wrong(x:{n} 'a):{n} 'a={value}\nsay:wrong({val})")
 add(0,n+' wrong nonnumeric',f"our echo(x:{n} 'a):{n} 'a=x\nsay:echo({n} "+("[true])" if n=="vec" else "[[true]])"))
 add(0,n+' shared mismatch',f"our fst(x:{n} 'a,y:{n} 'a):{n} 'a=x\nmy ints:{n} int={n} "+("[1]" if n=="vec" else "[[1]]")+f"\nmy floats:{n} float={n} "+("[1.0]" if n=="vec" else "[[1.0]]")+"\nsay:fst(ints,floats)")
 add(0,n+' unrelated rigid result',f"our bad(x:{n} 'a,y:{n} 'b):{n} 'b=x\nsay:bad({val},{val})")
 add(0,n+' constant in rigid result',f"our bad(x:{n} 'a):{n} 'a={n} "+("[1.0]" if n=="vec" else "[[1.0]]")+f"\nsay:bad({val})")
 add(0,n+' local named binder',f"my row:{n} 'a={val}\nsay:row")
 add(1,n+' local nominal',f"struct {n} 'a {{v:'a}}\nmy echo(x:{n} 'a):{n} 'a=x\nsay:echo({n} {{v:7}}).v")
for kind,inner in [('list','array'),('array','list')]:
 h=f"struct {kind} 'a {{v:'a}}\nstruct bag 'a {{items:{kind} ({inner} 'a)}}\nmy read(b:bag int)=b.items\n"
 add(0,kind+' bad field',h+'say: read (bag {items:[[7]]})')
 add(1,kind+' good field',h+'say: read (bag {items:'+kind+' {v:[7]}})')
for n, a, b in [('vec','[1]','[1.0]'),('mat','[[1]]','[[1.0]]')]:
 for row in ['','[] ']:
  add(0, n+' result-only name '+row, f"our bad(x:{n} 'a):{row}{n} 'b=x\nsay:bad({n} {a})")
  add(0, n+' distinct pinned '+row, f"our bad(x:{n} 'a,y:{n} 'b):{row}{n} 'b=x\nmy ia:{n} int={n} {a}\nmy fa:{n} float={n} {b}\nsay:bad(ia,fa)")
  add(0, n+' conditional mixed '+row, f"our bad(flag:bool,x:{n} 'a,y:{n} float):{row}{n} 'a=if flag:x else:y\nmy ia:{n} int={n} {a}\nmy fa:{n} float={n} {b}\nsay:bad(true,ia,fa)")
outcomes=[]
for wanted,name,src in cases:
 trial={}
 for mode,args in [('check',['check','--types-full','-']),('run',['run','--host','mock-server','-']),('cps',['run','--experimental-cps','-'])]:
  r=s.run([bin,*args],input=src,text=True,capture_output=True,timeout=20)
  trial[mode]=dict(rc=r.returncode,stdout=r.stdout,stderr=r.stderr)
 print(wanted,name,trial['check']['rc'],(trial['check']['stderr'] or trial['check']['stdout']).splitlines()[:1],(trial['run']['stderr'] or trial['run']['stdout']).splitlines()[:1],flush=True)
 outcomes.append(dict(name=name,wanted=wanted,source=src,results=trial))
pathlib.Path(out).write_text(json.dumps(outcomes,ensure_ascii=False,indent=2))
