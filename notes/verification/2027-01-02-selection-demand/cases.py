"""Vary number, spelling, width and nesting of arms; compare fresh CLIs."""
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
lines = [
    "my table = std::io::float_rows::create()",
    "std::io::float_rows::close table",
    "struct item {key:int,text:str,ok:bool,n:int}",
    "my shared = item {key:7,text:\"text\",ok:true,n:3}",
    "my $visits = 0",
]
expect = []
for k, width in [(2,3),(2,4),(3,8),(5,9),(7,4),(9,16),(32,5),(64,4),(65,4)]:
    for mode in ("elsif","mixed","nested"):
        if mode == "nested" and k > 32:  # parser depth guard
            continue
        lines.append(f"for i in 0..<{k+1}:")
        lines.append("    my v =")
        for i in range(k+1):
            if not i:
                arm = "if"
            elif i == k:
                arm = "else"
            elif mode == "nested" or (mode == "mixed" and i%2):
                arm = "else if"
            else:
                arm = "elsif"
            test = "" if i == k else f" i == {i}"
            values = [str(100*i+x) for x in range(width)]
            lines.append(f"        {arm}{test}:")
            lines.append("            &visits += 1")
            lines.append(f"            ({','.join(values)})")
            expect.append(f"({', '.join(values)})")
        lines.append("    say v")
lines.append("say $visits")
expect.append(str(len(expect)))
lines += [
    "for i in 0..<3:",
    "    my row =",
    "        if i == 0: (item {key:5,text:\"arm\",ok:false,n:9},shared)",
    "        else if i == 1: (shared,shared)",
    "        else: (shared,shared)",
    "    my (a,b) = row",
    "    say (a.key,a.text,a.ok,a.n,b.key,b.text,b.ok,b.n)",
]
expect += ["(5, arm, false, 9, 7, text, true, 3)"] + ["(7, text, true, 3, 7, text, true, 3)"]*2
src = d/"products.yu"
src.write_text("\n".join(lines)+"\n")
roots = None
for version in sys.argv[2:]:
    result = subprocess.run([d/version,"run","--print-roots",src], capture_output=True,
                            text=True, timeout=45)
    if result.returncode:
        sys.exit(result.stderr[:4096])
    *actual, last = result.stdout.splitlines()
    assert actual == expect, version
    assert last.startswith("run roots ") and roots in (None,last)
    roots = last
    print(version,len(expect))
