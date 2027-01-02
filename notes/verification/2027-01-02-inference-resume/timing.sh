# Keep input order and compare each group in both orders inside one sample.
sed -e 's/"before", "seed", "equal"/"before", "seed"/' \
    -e '/^assert len(inputs) == 20/a inputs.update(stationarity=12, regression=12, pcatools=12, stream=16, fit=16, examples=8)' \
    -e 's/chunks = min(n, 8)/chunks = n if i < 6 else min(n, 8)/' \
    -e '/assert n % chunks == 0/a\            assert chunks % 2 == 0' \
    -e 's/%6/%len(orders)/g' "$U/time.py" >"$P/time.py"
sed -e 's/"before", "seed", "equal"/"before", "seed"/' \
    -e 's/(cases\[3:\], "rest")/(cases[:6], "exposed"), (cases[6:], "control")/' \
    "$U/summary.py" >"$P/time-summary.py"
if [[ $variant == first ]]; then
    sed -i 's/"seed"/"first"/g' "$P/time.py" "$P/time-summary.py"
fi
# Distinguish the leading worker from the candidate named 'first'.
sed -i 's/"count", "first", "clock"/"count", "lead", "clock"/' "$P/time.py"
