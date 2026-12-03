from pathlib import Path
p=Path('fixtures')
seed=(p/'seed-capture.yu').read_text()
plain='''enum seed = one

enum stone = pebble

role Keep 'a:
    our x.keep: () -> str

impl Keep (list 'a):
    our xs.keep u = "kept"

'''
def put(label,text):
 assert text.endswith('\n')
 (p/(label+'.yu')).write_text(text)
def rec(i):
 return f'my loop{i}(n: int) = {{step{i}: loop{i} n}}'
def call(i,operand,meth='keep'):
 return f'my result{i} = [{operand}].{meth} ()'
for num in [0,1,3,5]:
 for kind in ['enum','earliest','latest']:
  if not num and kind!='enum':continue
  names=[rec(i) for i in range(num)]
  operand='seed::one' if kind=='enum' else 'loop0 0' if kind=='earliest' else f'loop{num-1} 300'
  expected=plain+'\n\n'.join([*names,call(0,operand)])+'\n'
  put(f'plain-{num}-{kind}',expected)
for j in range(18):
 s=seed.replace('"seed"','"'+'雪'*((j%7)+1)+' '+str(j)+'"')
 src=s[:s.index('my loop(n: int)')]
 m=1+j%5; pieces=[]
 for i in range(m):
  pieces.append(rec(i))
  if i%2==0:
   operand=[f'loop{i} {j}', 'seed::one','stone::pebble'][(j+i)%3]
   pieces.append(call(i,operand,'label' if (j+i)%4!=0 else 'keep'))
 pieces.append(call(m,f'loop{m-1} 139','keep'))
 put(f'groups-{j:02}',src+'\n\n'.join(pieces)+'\n')
long=seed.replace("Label(out = 'r)","Label(out = azure)").replace("type out = 'r","type out = rose")
short=seed.replace("Label(out = 'r)","Label(out = rose)").replace("type out = 'r","type out = rose")
put('physical-shift-azure',long)
put('physical-shift-rose',short)
n=Path('negative-fixtures')
(n/'loose-three-lf.yu').write_text(seed.replace('\n\n','\n\n\n',1))
(n/'duplicate-enum.yu').write_text('enum seed = one\n\n'+seed)
(n/'absent-bound-rec.yu').write_text(seed.replace('[seed::one].label','[missing 32].keep'))
