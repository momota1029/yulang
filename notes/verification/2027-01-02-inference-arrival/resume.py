"""Replay a tentative prefix and guard the transfer of its upper fixed point."""
from propagate import canonical, meet, propagate


def raw(seeds):
    return any(x != -1 and canonical(x) != x for x in seeds.values())


def run(early, edges, final, graph, result, cold):
    trial = []
    partial = propagate(early.upper,edges,trace=trial)
    # Every contributing seed must still be implied by the new problem.
    # Only edges that actually changed a cap need survive as witnesses.
    used = {(a,b) for a,b,changed,_ in trial if changed}
    reason = None
    if raw(early.upper) or raw(final.upper):
        reason = 'raw'
    elif any(x != -1 and (i not in final.upper or meet(x,final.upper[i]) != final.upper[i])
             for i,x in early.upper.items()):
        reason = 'seed'
    elif not used <= graph:
        reason = 'edge'
    out = dict(attempted=len(trial), proof_edges=len(used), cold=cold)
    if reason:
        return dict(out, remaining=cold, **{reason:1})

    # A retained edge is already closed when its sender hasn't tightened.
    # A port with no cap is scheduled later if it receives one.
    carry = {i:meet(x,partial.get(i,-1)) for i,x in final.upper.items()}
    old = set(edges)
    senders = {b for a,b in graph if carry[b] != -1 and
               ((a,b) not in old or carry[b] != partial.get(b,-1))}
    resumed = []
    after = propagate(carry, final.before, trace=resumed, senders=senders)
    assert after == result
    return dict(out, reused=1, reused_active=int(bool(trial)), remaining=len(resumed),
                saved=cold-len(resumed), no_work=int(not resumed and cold>0))


def test():
    from types import SimpleNamespace as Image
    from random import Random
    e = Image(upper={0:-1,1:4,2:1,3:-1})
    old = [(0,1),(3,0),(1,3)]
    for x in (1,4,5,-1):
        for edges in (old[:1],old[:2],old,old+[(1,2),(4,3)]):
            u = Image(upper={**e.upper,1:x,4:-1},before=edges)
            visits = []
            want = propagate(u.upper,edges,trace=visits)
            r = run(e,old,u,set(edges),want,len(visits))
            if x == 5:
                assert 'raw' in r
            elif x == -1:
                assert 'seed' in r
            elif len(edges) == 1:
                assert 'edge' in r
            else:
                assert 'reused' in r

    # Check guarded resumptions against a full solve after both addition
    # and deletion, also exercising transitions between frontier words.
    rng = Random(437)
    useful = fallbacks = 0
    for n in (5, 65, 131):
        for _ in range(100):
            e = Image(upper={i:rng.choice([-1,-1,4,2,8,16]) for i in range(n)})
            old = [(rng.randrange(n),rng.randrange(n)) for _ in range(2*n)]
            edges = old[:]
            rng.shuffle(edges)
            if rng.randrange(2):
                edges.pop()
            edges.extend([(n,0),(rng.randrange(n),n)])
            next_caps = {**e.upper,n:1}
            next_caps[0] = rng.choice([-1,1,2,4,16])
            u = Image(upper=next_caps,before=edges)
            visits = []
            expected = propagate(u.upper,edges,trace=visits)
            r = run(e,old,u,set(edges),expected,len(visits))
            useful += r.get('reused_active',0)
            fallbacks += 'reused' not in r
    assert useful and fallbacks


if __name__ == '__main__':
    test()
