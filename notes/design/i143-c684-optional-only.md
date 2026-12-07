# I-143 C684: optional-only closed records

A second exact profile is meant to allow C outside M, not just C ⊆ M.
Encode it in Common as the intersection of an open mandatory spine on M
and (a closed spine on C union exactEmpty). Both use one payload map, so a
label active in both channels has identically constrained payload probes.
At a visible label in C, the second component supplies that payload; the
first adds at most the same payload or trivial. At a label outside C, the
optional probe is unrestricted. This follows from probe laws, not from a
change to record values or optional syntax.

For a union of two closed flat spines, M is the overlap and C is the union.
This aims to recover a formerly deferred actual case where the default is
at a different label, while preserving the optional-only restriction.
Overlapping differing payloads still require a proved compatible frame.
If the target default label is optional-only, the new field must satisfy
both the old optional probe and the real fallback; using only the fallback
would be wrong. Treat that as a separate checked case or leave it deferred.
