"""Independent comparison of literal expected records emitted from production CST."""
from pathlib import Path
import json,sys
def top_fields(record):
 assert record.startswith('⟨') and record.endswith('⟩')
 token=record[1:-1]; stack=[]; quoted=False; escaped=False; fields=[]; start=0
 for i,c in enumerate(token):
  if quoted:
   if escaped: escaped=False
   elif c=='\\': escaped=True
   elif c=='"': quoted=False
   continue
  if c=='"': quoted=True
  elif c in '⟨[(': stack.append(c)
  elif c in '⟩])':
   assert stack and stack.pop()==dict(zip('⟩])','⟨[('))[c]
  elif c==',' and not stack:
   fields.append(token[start:i].strip()); start=i+1
 assert not stack and not quoted
 fields.append(token[start:].strip())
 return fields
data, one, expected, summary=map(Path,sys.argv[1:])
extra=[l for l in one.read_text().splitlines() if l.startswith("def case_")]
assert len(extra)==1
extra_name=extra[0].split()[1]
cases=[]
for l in data.read_text().splitlines()+extra:
 if not l.startswith('def case_'): continue
 _,right=l.split(' : Case := ',1)
 label,origin,ordinal,expected_record=top_fields(right)
 keys=top_fields(expected_record)
 assert len(keys)==7
 cases.append((label,origin,ordinal,keys))
assert len(cases)==74
counts=[0]*8; pairs=[]
same_file_diff_call=0; cross_origin_equal=0
for label,b,q,p in cases:
 row=[]
 for l2,c,r,t in cases:
  i=next((k for k in range(7) if p[k]!=t[k]),7)
  counts[i]+=1
  same_file_diff_call+=int(b==c and q!=r)
  cross_origin_equal+=int(b!=c and i==7)
  row.append(i)
 pairs.append(row)
out='''import Yulang.GeneralDeclarativeI65I74SurfaceA2S2CorpusData599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Corpus599
def independentCrossMatrix : Array (Array Nat) := #[\n'''
out+='  '+',\n  '.join('#['+','.join(map(str,row))+']' for row in pairs)+'\n]\n'
out+='\n'+extra[0]+'\n\ndef independentCrossCases : List Case := cases ++ ['+extra_name+']\n\n'
out+='end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.Corpus599\n'
expected.write_text(out)
view={'pairs':len(cases)**2,'earliest_index_0_to_6':counts[:7],'exact_records':counts[7],'same_file_different_call':same_file_diff_call,'different_original_bytes_same_record':cross_origin_equal}
summary.write_text(json.dumps(view,indent=2)+'\n')
print(json.dumps(view))
