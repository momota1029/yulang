#!/usr/bin/env python3
"""Run `yulang check --types-full` over every example we have and tally the outcomes.

Corpora:
  spec        every ```yulang block in spec/*.md (many are fragments with free names)
  playground  web/playground/examples/*.yu
  main__*     .yu programs that ran under yulang2, read from the pinned Y2 commit with git show
              (examples/, tests/yulang/regressions/{runtime,effect,diagnostics},
              tests/yulang/yulang-adversarial-corpus/)
  stripped__* the main__* corpora (except diagnostics) with `use` lines and `--`/`---`
              doc lines removed, to see what lies behind the first failure

  migrated__* with --migrated, check Y3 ports at matching tests/yulang paths separately.
              Never replace the main or stripped source with a port.

Usage: python3 tools/census/check_types_census.py OUTDIR [--bin target/debug/yulang] [--migrated] [--source-root TREE]
Writes OUTDIR/corpus/, OUTDIR/results.json and OUTDIR/summary.md.
Only the first diagnostic of each file is visible, because the CLI stops there.
"""
import argparse, collections, glob, json, os, re, subprocess
from concurrent.futures import ThreadPoolExecutor
from inference_time.contract import Y2_REVISION

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MAIN_DIRS = [
    "examples",
    "tests/yulang/regressions/runtime",
    "tests/yulang/regressions/effect",
    "tests/yulang/regressions/diagnostics",
    "tests/yulang/yulang-adversarial-corpus",
]
STRIP = re.compile(r"^\s*(use |---?( |$))")


def git(*args):
    return subprocess.run(["git", "-C", REPO, *args], capture_output=True, check=True).stdout


def extract(out, *, migrated=False, source_root=REPO):
    corpus = os.path.join(out, "corpus")
    os.makedirs(corpus, exist_ok=True)

    # Preserve sibling and child paths for file modules. Only count inputs
    # from this extraction, even when OUTDIR contains an earlier census.
    files = []

    def put(group, name, text):
        path = os.path.join(corpus, group, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
        files.append(path)

    for md in sorted(glob.glob(os.path.join(source_root, "spec", "*.md"))):
        with open(md) as source:
            lines = source.read().split("\n")
        i = 0
        while i < len(lines):
            if lines[i].strip() == "```yulang":
                j, buf = i + 1, []
                while j < len(lines) and lines[j].strip() != "```":
                    buf.append(lines[j])
                    j += 1
                base = os.path.basename(md)[:-3]
                put("spec", f"{base}__L{i + 1}.yu", "\n".join(buf) + "\n")
                i = j
            i += 1
    for f in sorted(glob.glob(os.path.join(source_root, "web", "playground", "examples", "*.yu"))):
        with open(f) as source:
            put("playground", os.path.basename(f), source.read())
    for d in MAIN_DIRS:
        tag = d.replace("/", "_")
        for p in git("ls-tree", "-rz", "--name-only", Y2_REVISION, "--", d).decode().split("\0"):
            if not p.endswith(".yu"):
                continue
            text = git("show", f"{Y2_REVISION}:{p}").decode(errors="replace")
            name = p[len(d) + 1 :]
            put(f"main__{tag}", name, text)
            if migrated and d.startswith("tests/yulang/") and os.path.isfile(os.path.join(source_root, p)):
                with open(os.path.join(source_root, p)) as port:
                    put(f"migrated__{tag}", name, port.read())
            if "diagnostics" not in d:
                kept = "".join(l for l in text.splitlines(True) if not STRIP.match(l))
                put(f"stripped__{tag}", name, kept)
    return sorted(files)


def type_flag(binary):
    # Older releases always printed full signatures. Detect their usage
    # error once, before running any corpus entry.
    p = subprocess.run([binary, "check", "--types-full", "-"], input="our id x = x\n",
                       capture_output=True, text=True, timeout=30)
    if p.returncode and "usage: yulang" in p.stderr and "--types-full" not in p.stderr:
        return "--types"
    p.check_returncode()
    return "--types-full"


def run_one(binary, path, sources, flag="--types-full"):
    try:
        p = subprocess.run([binary, "check", flag, path], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        return dict(file=path, status="timeout", cause="timeout")
    r = dict(file=path, rc=p.returncode, out=p.stdout, err=p.stderr.strip()[-2000:])
    if p.returncode == 0:
        lines = [l for l in p.stdout.splitlines() if l.strip()]
        r["ellipsis"] = [l for l in lines if l.rstrip().endswith("…")]
        r["status"] = "ok_ellipsis" if r["ellipsis"] else "ok"
        r["cause"] = r["status"]
        return r
    if "panicked" in p.stderr:
        r["status"], r["cause"] = "panic", "panic"
        return r
    last = p.stderr.strip().splitlines()[-1] if p.stderr.strip() else ""
    m = re.search(r":(\d+)\.\.(\d+): (.*)$", last)
    r["status"] = "error"
    if m:
        a, b = int(m.group(1)), int(m.group(2))
        r["cause"] = m.group(3)
        # Spans in imported files refer to the module, not the entry point.
        source = last[:m.start()]
        if source in sources:
            with open(source, "rb") as f:
                r["snippet"] = f.read()[a:b].decode(errors="replace")[:80]
            if source != path:
                r["source"] = source
    else:
        r["cause"] = last[:200] or "unknown"
    if r["cause"].startswith("ModuleLoad"):
        r["cause"] = "ModuleLoad"
    return r


def family(cause):
    return re.sub(r"\(.*", "(..)", cause)


def summarize(res, out):
    def group(r):
        return os.path.relpath(r["file"], os.path.join(out, "corpus")).split(os.sep)[0]

    rows = ["# Full public types census", "", "| corpus | files | ok | ok with … | errors by family |", "|---|---|---|---|---|"]
    by = collections.defaultdict(list)
    for r in res:
        by[group(r)].append(r)
    for g in sorted(by):
        rs = by[g]
        fam = collections.Counter(family(r["cause"]) for r in rs if r["status"] not in ("ok", "ok_ellipsis"))
        rows.append(
            f"| {g} | {len(rs)} | {sum(r['status'] == 'ok' for r in rs)} | "
            f"{sum(r['status'] == 'ok_ellipsis' for r in rs)} | "
            + ", ".join(f"{k} {n}" for k, n in fam.most_common())
            + " |"
        )
    rows += ["", "## Causes with examples", ""]
    for g in sorted(by):
        rows += [f"### {g}", ""]
        c = collections.Counter(r["cause"] for r in by[g])
        base = os.path.join(out, "corpus", g)

        def describe(e):
            label = f"`{os.path.relpath(e['file'], base)}`"
            if "source" in e:
                label += f" in `{os.path.relpath(e['source'], base)}`"
            if e.get("snippet"):
                label += f" at `{e['snippet'][:40]!r}`"
            return label

        for cause, n in c.most_common():
            ex = [r for r in by[g] if r["cause"] == cause][:3]
            shown = "; ".join(map(describe, ex))
            rows.append(f"- {n} × `{cause}` — {shown}")
        rows.append("")
    open(os.path.join(out, "summary.md"), "w").write("\n".join(rows) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--bin", default=os.path.join(REPO, "target", "debug", "yulang"))
    ap.add_argument("--migrated", action="store_true", help="also check Y3 ports in separate groups")
    ap.add_argument("--source-root", default=REPO, help="Y3 tree for spec, playground and ports")
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    if not os.path.isdir(os.path.join(a.source_root, "spec")):
        ap.error("--source-root must point to a Y3 tree containing spec/")
    files = extract(out, migrated=a.migrated, source_root=a.source_root)
    sources = set(files)
    flag = type_flag(a.bin)
    with ThreadPoolExecutor(8) as ex:
        res = list(ex.map(lambda f: run_one(a.bin, f, sources, flag), files))
    json.dump(res, open(os.path.join(out, "results.json"), "w"), ensure_ascii=False, indent=1)
    summarize(res, out)
    print(f"{len(res)} files -> {out}/summary.md")


if __name__ == "__main__":
    main()
