# Exact archived route verification

The archived `Goal651` imports 4,708 pinned files including the exact
`Pilot648` normal resolver. Strict direct compilation completed with 827
rebuilt modules, reusing 3,881 byte-identical source modules with the
recorded Lean 4.35.0 `--trust=0` trace and independently rehashed input and
object. The direct rebuilds and new proof checks used
`-j 1 --trust=0 -DwarningAsError=true`. Every archived source and object
ledger entry was read back. Neither a whole current Lake build nor a fresh
rebuild of the 3,881 cache modules is being claimed.

For joined replay the module named `FrozenStatic670` is a separately
built import shim importing the exact archived Goal651, not C670's
synthetic normal route. The unchanged C670 bridge is rebuilt in that
environment and its eight declarations are audited separately. The
original `runPilot648` serves the old normal route. Two independent joined
executions can each rebuild the new C671 proof code into empty outputs and
reuse the verified original object pool read-only.

The independent companion original moves the entry role and signature
to row 15 at [824,832) and [847,852), versus row 14 at [751,759) and
[774,779) in the ordinary entry. The underlying forbidden `wrong` token
remains the same `spare.yu` row 1 [131,136). Comparing only the bad method
token, or reusing the ordinary entry's complete packet, loses provenance.
The test retains the exact packet derived from each bundle.

This does not replace a native run. It uses a controlled test product
for the diagnostic guard and proves that it cannot affect the actual old
normal branch. Keep the I-137 native completeness obligation open.
