# I-134 preparation: one authored declaration and a four-slot shift

C662 showed a conditional fact using two retained preludes, and a
synthetic one-slot shift. This packet uses two actual UTF-8 source
bundles. The second changes the first by exactly one otherwise unused
declaration, `enum sparec = extra`, after `enum e = t`. The included
loaded child is byte-identical. The original query row is 15 versus 16.

Running both original readers using Lean (not Rust) independently
produces ids 28 and 32, field key 111 in each, and a genuine self-edge.
Passing each original source id gets a view, and crossing the ids
returns none. The concrete numbers are from the executable replay,
not from a closed kernel reduction of this two-bundle fixture.

Separately kernel-checked, for every pair of independently attested
preludes: the graph's actual item id is four times the retained
declaration count and its field code is derived from the precise
recursive field. If the retained count increases by one, the id
increases by four. If the written recursive label is unchanged, the
canonical regular value is unchanged, but neither new graph validates
the other's original id. This derives both from the authored relation
and existing exact graph, not by modifying a graph or giving the
checker the hypothetical shift as an input.

The arithmetic law and conditional value equality have strict axiom
audits; the actual source pair is checked using direct Lean execution.
A monolithic kernel reduction of both full bundles was time-limited
and not used in the proof. Existing frozen declarations, I-134 final
statement, rule interpretation, and Yulang2 are unchanged/unverified.

Replay with the verified C662 I-134 dependency closure:

    bash notes/design/i134-c663/replay.sh CHECKOUT LEAN_BINARY VERIFIED_C662_I134_OBJECTS EMPTY_OUTPUT

The base directory is the objects directory from the C662 I-134
focused replay. This command verifies the copied fixture bytes and
the exact one-declaration diff, then runs strict proof checks and
the executable pair. See [replay.log](replay.log).
