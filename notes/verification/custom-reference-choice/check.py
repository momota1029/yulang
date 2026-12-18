from pathlib import Path
import json, subprocess, sys, time
r=Path(__file__).parent
rows=json.loads((r/"expect.json").read_text())
binary=sys.argv[1]
baseline=len(sys.argv)>2 and sys.argv[2]=="--baseline"
bad=[]
for q in rows:
 f=r/(q["name"]+".yu")
 s=time.monotonic()
 p=subprocess.run([binary,"run","--print-roots",f],text=True,capture_output=True,timeout=12)
 elapsed=1000*(time.monotonic()-s)
 code=q["baseline"] if baseline else q["code"]
 good=p.returncode==code and (baseline or p.stdout==q["out"])
 if not good: bad.append(q["name"])
 err=p.stderr.strip().replace(str(f),"<source>")
 print(f'{q["name"]:36} {"PASS" if good else "FAIL"} ({elapsed:.2f} ms) rc={p.returncode} stdout={p.stdout!r} {err}',flush=True)
if bad: print("UNEXPECTED",bad);sys.exit(1)
