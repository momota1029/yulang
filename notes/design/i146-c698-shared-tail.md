# C698 / I-146: explicit heads and one shared residual

I-146 at integration b228e55 supersedes the proposed action-scope narrowing.
Do not use ActionScope.Proposed as a fragment gate. Re-run CandidateF's checked
callback and record its resolved declaration identity and permission source.
Keeping the resolved AST is not a claim about Rust elaboration.

Use the entire existing Common carrier. Internally distinguish existing
operation occurrences at the resolution scope (a fixed-arity head) from
the head admitted by a handler-visibility contract. The latter is the set of
all occurrences of the resolved key(s) with every coordinate exactly zero,
of any represented length. Merely using a Common.head at a larger fixed
arity, testing the first coordinate, or changing declarative Typing would
not repair the C697 counterexample.

The row lemma is general on all handled key lists K and all rows r,s:
  residual K r <= s
  iff exists e, r <= captureHead K ∪ e and e <= s.
The shared e is not given to the checker. It can be chosen as residual K r
in the proof. Forward/reverse characterizations remain exact when a union
of return/arm rows is added to the output. Protected same-key occurrences
and distinct keys pass through. The annotation head in the callback input
and the shared tail in its result are distinct from occurrence producers.
This preserves the existing public syntax [head, 'a] and ['a].

First connect this general shared-tail code to the actual C695 deferral
on the archived resolved unit/row callback slice (arbitrary r and s);
then prove the exact full arrow model under all value/row assignments.
The next bridge must be generated from compositional constraints, not a
callback-specific recovery path. No exterior entry or (a)-(c) is frozen.
