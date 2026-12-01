# C513: strict directed boundaries, and a negative whole-process memory result

Two exact kernel controls test scope outside the favorable typed chain:

- A literal directed three-cycle with no reciprocal edges leaves three classes and all nine strict closure pairs. Its real self-reach remains true. The exact implementation is therefore **not** a full SCC algorithm or a claim that all strong components are compressed.
- Two separate reciprocal pairs with one-way arrows between them and to a terminal singleton preserve direction, both real cyclic diagonals, and the false diagonals of the terminal and disconnected names. Six original names become four class keys and five true quotient pairs.

## Whole-process RSS controls

Both branches execute the exact GitHub-readback Lean modules via the same `lean --run` source, warning-as-error, trust 0, one thread, fresh processes. The width checksum is checked. Python's Linux `wait4` reports each individual Lean process peak RSS in KiB. All runs carry the same imported environment; import-only runs have the same program but do not build a packet. Wall numbers in this control include import, unlike the separate packet timings.

Import-only high-water is already around 2.85 million KiB, and the packet variants do not show a meaningful difference within this measure. This is a **negative result on whole-process high-water**, not a sign that retained table counts are wrong, nor a measurement of incremental live bytes, allocation volume, production Rust, or a guarantee across programs. Use a tighter allocation/profile harness before making a memory-efficiency claim beyond the explicitly counted graph rows.

```text
Linux wait4 ru_maxrss KiB; new process for each sample; wall includes import
import-only [(2837416, 7.017), (2849792, 1.664), (2849868, 1.515)] 2849792
0 dual sample 1 (2850420, 1.409)
0 sparse sample 1 (2850436, 1.336)
0 sparse sample 2 (2850432, 1.375)
0 dual sample 2 (2850428, 1.399)
0 dual sample 3 (2850428, 1.275)
0 sparse sample 3 (2850440, 1.445)
0 dual median peak KiB 2850428
0 sparse median peak KiB 2850436
16 dual sample 1 (2850428, 2.019)
16 sparse sample 1 (2850432, 1.342)
16 sparse sample 2 (2850436, 1.433)
16 dual sample 2 (2850432, 2.018)
16 dual sample 3 (2850432, 2.195)
16 sparse sample 3 (2850432, 1.486)
16 dual median peak KiB 2850432
16 sparse median peak KiB 2850432
24 dual sample 1 (2850432, 5.324)
24 sparse sample 1 (2850428, 1.744)
24 sparse sample 2 (2850356, 1.815)
24 dual sample 2 (2850428, 5.154)
24 dual sample 3 (2850268, 5.177)
24 sparse sample 3 (2850432, 1.793)
24 dual median peak KiB 2850428
24 sparse median peak KiB 2850428
32 dual sample 1 (2849828, 14.733)
32 sparse sample 1 (2850352, 2.311)
32 sparse sample 2 (2850428, 2.064)
32 dual sample 2 (2850028, 15.105)
32 dual sample 3 (2849988, 15.142)
32 sparse sample 3 (2850428, 2.026)
32 dual median peak KiB 2849988
32 sparse median peak KiB 2850428
```

### Measurement harnesses

```lean
import Yulang.GeneralDeclarativeI65I74G07SparseSeedC415Packet513
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def memRunOne513 (replay : Nat → Option (List (Nat × Nat))) (n : Nat) : IO Unit :=
  match replay n with
  | none => throw (IO.userError "expected complete packet")
  | some w =>
    let checksum := w.foldl (fun acc p => acc+p.1+p.2) 0
    IO.println s!"checksum {checksum}"

def main (args : List String) : IO Unit := do
  let size := (args[1]?.bind String.toNat?).getD 0
  match args[0]? with
  | some "import" => IO.println "import only"
  | some "dual" => memRunOne513 dualOnConnected513 size
  | some "sparse" => memRunOne513 sparseSeedOnConnected513 size
  | _ => throw (IO.userError "usage: import|dual|sparse [edges]")
```

```python
import os, resource, statistics, subprocess, sys, time
from pathlib import Path
root = Path(__file__).resolve().parents[1]
lean = root.parent / 'yulang-lean-4.35.0-verified' / 'lean-4.35.0-linux' / 'bin' / 'lean'
env = os.environ | {'LEAN_PATH': str(root / 'replay513' / 'build'), 'LEAN_NUM_THREADS': '1'}

def run(tag, n=0):
    command = [str(lean), '--trust=0', '-DwarningAsError=true', '-j', '1', '-M', '4800',
               '--run', str(root / 'bench' / 'MemoryControl.lean'), tag, str(n)]
    import tempfile
    with tempfile.TemporaryFile() as out:
        start = time.monotonic()
        p = subprocess.Popen(command, env=env, stdout=out, stderr=out)
        # Need the individual child high-water mark rather than a cumulative children maximum.
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - start
        out.seek(0)
        actual = out.read().decode().strip()
        expected = 'import only' if tag == 'import' else f'checksum {44+4*n}'
        if p.returncode != 0 or actual != expected:
            raise RuntimeError((p.returncode, actual, expected))
        return usage.ru_maxrss, round(wall, 3)

print('Linux wait4 ru_maxrss KiB; new process for each sample; wall includes import', flush=True)
base = [run('import') for _ in range(3)]
print('import-only', base, statistics.median(x[0] for x in base), flush=True)
for n in [0,16,24,32]:
    results = {tag: [] for tag in ['dual','sparse']}
    for j in range(3):
        for tag in (['dual','sparse'] if j%2==0 else ['sparse','dual']):
            v=run(tag,n)
            results[tag].append(v)
            print(n, tag, 'sample',j+1,v,flush=True)
    for tag,xs in results.items():
        print(n,tag,'median peak KiB',statistics.median(x[0] for x in xs),flush=True)
```
