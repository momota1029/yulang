"""Scheduling hypotheses. Times in ns. No case, iteration or cut is crossed."""
from collections import Counter
from heapq import heappop, heappush


def dag(jobs, sample, observed):
    """Optimistic list scheduling with earlier visits given priority.

    Actual misses impose a conservative finish-to-start order in this
    simulation. A shared snapshot can sometimes allow equality instead.
    """
    times = [job[sample] for job in jobs]
    incoming = [job["deps"].copy() for job in jobs]
    if observed:
        for i, job in enumerate(jobs):
            incoming[i].update(job["positive"])
            for j in job["negative"]:
                incoming[j].add(i)
    outgoing = [[] for _ in jobs]
    ready, running, path = [], [], []
    for i, deps in enumerate(incoming):
        for j in deps:
            assert 0 <= j < i
            outgoing[j].append(i)
        path.append(times[i] + max((path[j] for j in deps), default=0))
        if not deps:
            heappush(ready, i)
    width = len(ready)
    now = 0
    scheduled = 0
    while ready or running:
        while ready and len(running) < 2:
            i = heappop(ready)
            heappush(running, (now + times[i], i))
            scheduled += 1
        now = running[0][0]
        while running and running[0][0] == now:
            _, i = heappop(running)
            for j in outgoing[i]:
                incoming[j].remove(i)
                if not incoming[j]:
                    heappush(ready, j)
    assert scheduled == len(jobs)
    serial = sum(times)
    bound = max((serial + 1)//2, max(path, default=0))
    assert bound <= now <= serial
    return width, serial - now, serial - bound


def blocks(jobs, limit, oracle):
    """Consecutive jobs sharing a snapshot at lo. Keep publication in order."""
    lo = 0
    while lo < len(jobs):
        hi = lo
        while hi < min(lo + limit, len(jobs)):
            job = jobs[hi]
            if job["part"] != jobs[lo]["part"] or not job["pre"]:
                break
            if any(i >= lo for i in job["deps"]):
                break
            if oracle and (not job["good"] or any(i >= lo for i in job["positive"])):
                break
            hi += 1
        if hi - lo >= 2:
            yield lo, hi
        lo = max(hi, lo + 1)


def split(batch, sample, by_size):
    if not by_size:
        return sum(j[sample] for j in batch[:len(batch)//2])
    # Approximate work at dispatch by source length, with no timing oracle.
    load = [0,0]
    first = 0
    for job in sorted(batch, key=lambda j: -j["size"]):
        lane = int(load[1] < load[0])
        load[lane] += max(1, job["size"])
        if lane == 0:
            first += job[sample]
    return first


def estimate(jobs, sample, limit=32, oracle=False, by_size=False):
    counts = Counter()
    for lo,hi in blocks(jobs, limit, oracle):
        batch = jobs[lo:hi]
        counts["blocks"] += 1
        counts["sent"] += hi-lo
        counts["full"] += hi-lo == limit
        counts["ge8"] += hi-lo >= 8
        total = sum(j[sample] for j in batch)
        first = split(batch, sample, by_size)
        parallel = max(first, total-first)
        assert 0 < parallel <= total
        conflict = any(i >= lo for j in batch for i in j["positive"])
        rejected = any(not j["good"] for j in batch)
        counts["conflicts"] += conflict
        counts["rejected"] += rejected
        counts["sent_ns"] += total
        if conflict or rejected:
            # Charge one full speculative run plus the original serial run.
            assert not oracle
            counts["waste"] += total
            counts["failed"] += 1
            counts["gain"] -= parallel
        else:
            counts["gain"] += total - parallel
    return counts


def prefix(jobs, sample, limit=32, minimum=2):
    """Main thread keeps its original prefix. Only the helper runs ahead.

    Each lane can consume its own previous results. Cut when a known
    dependency would cross from the first lane to the second. On a
    conflict at validation, resume serially at the first invalid result.
    """
    counts = Counter()
    lo = 0
    while lo < len(jobs):
        end = lo
        while end < min(lo+limit, len(jobs)):
            if not jobs[end]["plain"] or jobs[end]["part"] != jobs[lo]["part"]:
                break
            # An unpublished dependency inside the candidate interval
            # can be tried on the same lane. Failure invalidates its tail.
            if jobs[end]["blocked"] < lo:
                break
            end += 1
        # Allow dependent jobs on the same lane. Rank cuts by balanced
        # work from body lengths. Ignore measured times until validation.
        lengths = [0]
        for j in jobs[lo:end]:
            lengths.append(lengths[-1]+max(1,j["size"]))
        best = (0,0,0)
        for mid in range(lo+1,end):
            hi = mid
            while hi < end and not any(lo <= i < mid for i in jobs[hi]["deps"]):
                hi += 1
            if hi - lo >= minimum and hi > mid:
                score = min(lengths[mid-lo], lengths[hi-lo]-lengths[mid-lo])
                best = max(best,(score,hi,mid))
        if not best[0]:
            lo += 1
            continue
        _,hi,mid = best
        counts["blocks"] += 1
        counts["sent"] += hi-lo
        counts["ge8"] += hi-lo >= 8
        counts["full"] += hi-lo == limit
        first = sum(j[sample] for j in jobs[lo:mid])
        second = sum(j[sample] for j in jobs[mid:hi])
        counts["sent_ns"] += first + second
        ok = all(j["good"] for j in jobs[lo:mid])
        stop = mid
        if ok:
            while stop < hi:
                j = jobs[stop]
                if not j["good"] or any(lo <= i < mid for i in j["positive"]):
                    break
                stop += 1
        if stop < hi:
            counts["failed"] += 1
            counts["rejected"] += not ok or not jobs[stop]["good"]
            counts["conflicts"] += any(lo <= i < mid for i in jobs[stop]["positive"])
        waste = sum(j[sample] for j in jobs[stop:hi])
        counts["waste"] += waste
        counts["gain"] += min(first,second) - waste
        lo = hi
    return counts


def ahead(jobs, sample, window=32, learn=False):
    """Send ready future jobs to one helper, keep the main lane authoritative.

    Each helper job uses the same starting table. At its serial turn
    wait for that result only. Keep independent successes on a miss.
    The helper is idle at the start and end of each window.
    """
    counts = Counter()
    lo = 0
    while lo < len(jobs):
        end = lo + 1
        while end < len(jobs) and jobs[end]["part"] == jobs[lo]["part"]:
            end += 1
        history = []
        for start in range(lo, end, window):
            stop = min(start+window, end)
            main = helper = left = right = serial = 0
            chosen = []
            # Use only earlier windows in this segment to estimate success.
            active = not learn or not history or 2*sum(history) >= len(history)
            for i in range(start, stop):
                j = jobs[i]
                length = max(1,j["size"])
                if (active and j["pre"] and not any(k >= start for k in j["deps"])
                        and right + length <= left):
                    chosen.append(i)
                    right += length
                else:
                    left += length
            if chosen:
                counts["blocks"] += 1
                counts["sent"] += len(chosen)
                counts["ge8"] += len(chosen) >= 8
                counts["full"] += len(chosen) == window-1
            selected = set(chosen)
            for i in range(start,stop):
                j = jobs[i]
                cost = j[sample]
                serial += cost
                if j["pre"]:
                    history.append(j["good"])
                if i not in selected:
                    main += cost
                    continue
                helper += cost
                main = max(main, helper)
                counts["sent_ns"] += cost
                conflict = any(k >= start for k in j["positive"])
                counts["conflicts"] += conflict
                counts["rejected"] += not j["good"]
                if conflict or not j["good"]:
                    counts["failed"] += 1
                    counts["waste"] += cost
                    main += cost
            history = history[-16:]
            assert 2*main >= serial
            counts["gain"] += serial - main
        lo = end
    return counts


def rolling(jobs, sample, window=32, minimum=0, richer=False, throttle=False, warm=False):
    """Dispatch as a worker becomes free, retaining sequential publication.

    Each result has its own snapshot index. Selection uses source bytes,
    dependency positions and completion events, never a future timer.
    """
    counts = Counter()
    start = 0
    while start < len(jobs):
        end = start + 1
        while end < len(jobs) and jobs[end]["part"] == jobs[start]["part"]:
            end += 1
        main = helper = serial = 0
        pending = {}
        failures = 2 if warm else 0
        for i in range(start,end):
            if i > start and jobs[i-1]["pre"]:
                failures = 0 if jobs[i-1]["good"] else failures + 1
            cost = jobs[i][sample]
            serial += cost
            if i in pending:
                finish, valid = pending.pop(i)
                main = max(main, finish)
                if valid:
                    continue
            # Even if the helper finishes before the main lane, it
            # cannot consume the current job before publication.
            finish = main + cost
            while max(main,helper) < finish and not (throttle and failures >= 2):
                when = max(main,helper)
                target = None
                room = jobs[i]["size"]
                for k in range(i+1,min(end,i+window)):
                    if k in pending:
                        continue
                    row = jobs[k]
                    if (row["pre"] and minimum <= row["size"] <= room
                            and not any(d >= i for d in row["deps"])):
                        target = k
                        break
                    room += row["size"]
                if target is None:
                    break
                j = jobs[target]
                conflict = any(d >= i for d in j["positive"])
                valid = (j["good"] or (richer and j["opaque"])) and not conflict
                helper = when + j[sample]
                pending[target] = helper, valid
                counts["sent"] += 1
                counts["blocks"] += 1
                counts["sent_ns"] += j[sample]
                counts["rejected"] += not (j["good"] or (richer and j["opaque"]))
                counts["conflicts"] += conflict
                if not valid:
                    counts["failed"] += 1
                    counts["waste"] += j[sample]
            main = finish
        assert not pending and main >= helper and 2*main >= serial
        counts["gain"] += serial - main
        start = end
    return counts
