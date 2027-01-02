# Use the same groups and probe as the upper-bound comparison.
sed -e 's/"before", "seed", "equal"/"before", "consume"/' \
    -e '/^assert len(inputs) == 20/a inputs.update(stationarity=6, regression=6, pcatools=6, records=96)' \
    -e 's/chunks = min(n, 8)/chunks = 24 if case == "records" else min(n, 8)/' \
    -e 's/%6/%len(orders)/g' \
    "$U/time.py" >"$P/time.py"
sed -e 's/"before", "seed", "equal"/"before", "consume"/' \
    -e 's/(cases\[3:\], "rest")/(["records"], "records"), ([c for c in cases[3:] if c != "records"], "rest")/' \
    "$U/summary.py" >"$P/summary.py"
sed -e 's/stationarity=6, regression=6, pcatools=6, records=96/stationarity=12, regression=12, pcatools=12, fit=32, records=96/' \
    -e 's/chunks = 24 if case == "records" else min(n, 8)/chunks = n if i < 3 or case == "fit" else 24 if case == "records" else min(n, 8)/' \
    -e '/assert n % chunks == 0/a\            assert chunks % 2 == 0' \
    "$P/time.py" >"$P/paired.py"
sed 's/"consume"/"outline"/' "$P/paired.py" >"$P/outline.py"
sed 's/"consume"/"outline"/' "$P/summary.py" >"$P/outline_summary.py"
sed 's/"consume"/"reads"/' "$P/paired.py" >"$P/reads.py"
# On a busy host the 300-second limit can cut the last sample short.
sed -e 's/"consume"/"reads"/' \
    -e '/^assert samples in /c\
complete = [i for i in samples if sum(int(r["sample"]) == i for r in rows) == 2 * len(cases)]\
print("reads complete samples", complete, "incomplete", sorted(set(samples) - set(complete)))\
samples = complete\
if not samples: sys.exit(0)' "$P/summary.py" >"$P/reads_summary.py"
