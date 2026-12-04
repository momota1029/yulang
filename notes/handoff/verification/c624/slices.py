from pathlib import Path
import sys
a,b=[Path(x).read_bytes() for x in sys.argv[1:]]
old='our x.left_label u = "左"'.encode('utf-8')
new=b'our x.left_label u = rose::one'
assert a.count(old)==1 and a.replace(old,new)==b
for lo,hi,exp in [
 (574,607,b"    where 'a: LeftLabel(out = 'x)"),
 (608,645,b"    where 'a: RightLabel(out = azure)"),
 (661,663,b"'x"),
 (868,876,b"prepared"),
]:
 print(lo,hi,repr(b[lo:hi]))
 assert b[lo:hi].strip()==exp.strip()
print('PASS single-body byte-changing diff; all four original-byte slices')
