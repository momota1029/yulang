"""Join timed visits with a separate detailed traversal and discard addresses."""
from collections import Counter
import csv
from pathlib import Path
import sys

from read import cases, timed


def sequence(wave, counts, partial):
    """One CallOrder iteration. Preserve skips that may mutate state as cuts."""
    writer = {}
    attempts = []
    part = 0
    restored = set()
    for entry in wave.entries:
        status = entry.status
        if partial and not status:
            break
        assert status
        counts[status] += 1
        counts.update(entry.metrics)
        if status == "known":
            assert entry.ids[0] in wave.known
            continue
        if status not in ("collect", "restore"):
            part += 1
            continue
        if status == "restore":
            part += 1
            for i in entry.ids:
                writer[i] = -1
                restored.add(i)
            continue
        if entry.exported:
            for i in entry.ids:
                assert i not in writer and i not in wave.known
                writer[i] = len(attempts)
        attempts.append((entry, part, restored))
        restored = set()

    owners = {i: j for j,(entry,_,_) in enumerate(attempts) for i in entry.ids}
    jobs = []
    base = set(wave.known)
    for j, (entry, part, restored) in enumerate(attempts):
        base.update(restored)
        ids = set(entry.ids)
        counts["definitions"] += len(ids)
        counts["multi"] += len(ids) > 1
        counts["exported"] += entry.exported
        counts["preview"] += wave.flags[0]
        for metric, name in (("dots","with_dots"), ("selectors","with_selectors"),
                             ("optional","with_optional"), ("residual","with_residual"), ("outside","external_wait"),
                             ("wait","internal_wait")):
            counts[name] += bool(entry.metrics[metric])
            counts[name + "_failed"] += bool(entry.metrics[metric]) and not entry.exported
        lex = set().union(*(wave.lexical[i] for i in ids)) - ids
        deps = set().union(*(wave.edges[i] for i in ids)) - ids
        assert lex <= deps
        if wave.flags[0]:
            # A preview can supply a scheme after an empty OnceCell read.
            assert not any(i in writer for i in entry.reads)
        else:
            assert entry.reads <= base
            assert not (entry.misses & base)
        hits = entry.reads - ids
        misses = entry.misses - ids
        local_hits = {i for i in hits if writer.get(i,-1) >= 0}
        local_misses = {i for i in misses if writer.get(i,-1) >= 0}
        assert all(writer[i] < j for i in local_hits)
        assert all(writer[i] > j for i in local_misses)
        counts["late_hit"] += len(local_hits - deps)
        counts["late_reader"] += bool(local_hits - deps)
        counts["future_write"] += len(local_misses)
        counts["new_wait"] += len(entry.waits - deps - ids)
        counts["lex_ready"] += lex <= wave.known
        counts["start_ready"] += deps <= wave.known
        counts["reads_ready"] += deps | hits <= wave.known
        counts["at_turn"] += deps <= base
        counts["lost_at_start"] += deps <= wave.known and not hits <= wave.known
        counts["no_export_ready"] += deps <= wave.known and not entry.exported
        plain = not any(wave.flags[:4]) and entry.pre
        blocked = min((owners.get(i,-1) for i in deps - base), default=j)
        pre = plain and deps <= base
        completed = (pre and entry.post and entry.exported
                     and not entry.metrics["inner"] and not entry.metrics["outside"])
        good = completed and entry.portable
        opaque = completed and not entry.portable
        counts["opaque"] += opaque
        strict = pre and entry.clean_before and not entry.stored
        checked = strict and good and entry.clean_after
        counts["strict"] += strict
        counts["checked"] += checked
        counts["initial_ready_export"] += deps <= wave.known and bool(entry.exported)
        counts["additional"] += bool(deps - lex)
        counts["missing_later"] += bool(local_misses)
        counts["pre"] += pre
        counts["good"] += good
        jobs.append(dict(
            part=part, first=entry.ids[0], size=sum(wave.sizes[i] for i in ids),
            n=len(ids), result=entry.exported, layout=entry.metrics["layout"], plain=int(plain), blocked=blocked, pre=int(pre), good=int(good),
            strict=int(strict), checked=int(checked), opaque=int(opaque),
            deps={owners[i] for i in deps if i in owners},
            positive={writer[i] for i in local_hits},
            negative={writer[i] for i in local_misses},
        ))
        assert all(i < j for i in jobs[-1]["deps"])
        if entry.exported:
            base.update(ids)
    width = sum(set().union(*(wave.edges[i] for i in e.ids)) - set(e.ids)
                <= wave.known for e,_,_ in attempts)
    counts["max_ready"] = max(counts["max_ready"],width)
    for size in (1,2,8,32):
        counts[f"ready_ge{size}"] += width >= size
    return jobs


def rows(path, times, partial=False):
    for key, waves, counts in cases(path):
        counts["waves"] = len(waves)
        counts["max_ready"] = 0
        serial = 0
        all_jobs = []
        for index, wave in enumerate(waves):
            jobs = sequence(wave, counts, partial)
            for job in jobs:
                for field in ("deps", "positive", "negative"):
                    job[field] = " ".join(map(str, sorted(job[field])))
                for sample, data in enumerate(times):
                    first, n, result, ns = data[key][serial]
                    assert (first, n, result) == (job["first"], job["n"], job["result"] + job["layout"])
                    if sample:
                        job[f"t{sample}"] = ns
                serial += 1
                all_jobs.append(dict(pass_id=key[0], file=key[1], wave=index, **job))
        assert all(len(data[key]) == serial for data in times)
        yield key, counts, all_jobs


def save(path, records):
    with path.open("w") as f:
        out = csv.DictWriter(f, list(dict.fromkeys(k for r in records for k in r)),
                             restval=0, lineterminator="\n")
        out.writeheader()
        out.writerows(records)


def main(folder):
    audit = [dict(file=k[1], **stats) for k,stats,_ in rows(folder/"focus.events", [], True)]
    assert len(audit) == 5
    save(folder/"focus.csv", audit)
    times = [timed(folder/f"trace{i}.events") for i in range(4)]
    totals = {}
    for name in ("base", "trace"):
        for i in range(1,4):
            for line in (folder/f"{name}{i}.out").read_text().splitlines():
                case, p, idx, cpu, wall = line.split()
                assert case == "CASE"
                key = int(p),int(idx)
                totals.setdefault(key, {})[f"{name}{i}"] = int(wall)
                totals[key][f"cpu_{name}{i}"] = int(cpu)
    stats, jobs = [], []
    for key, counts, series in rows(folder/"detail.events", times):
        assert len(totals[key]) == 12
        stats.append(dict(pass_id=key[0], file=key[1], **counts, **totals[key]))
        jobs.extend(series)
    assert list(totals) == [(p,i) for p in [1,2] for i in range(43)]
    assert len(stats) == len(totals)
    save(folder/"cases.csv", stats)
    save(folder/"jobs.csv", jobs)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
