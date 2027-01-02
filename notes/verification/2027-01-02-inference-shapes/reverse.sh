# Same CPU, workers and chunk size. Reverse the leading side in each pair.
sed '/^orders = /a orders.reverse()' "$P/time.py" >"$P/reverse.py"
time timeout 340 taskset -c "${CPU:-10}" python3 -B "$P/reverse.py" "$P" >"$out/reverse.csv"
python3 -B "$P/time-summary.py" "$out/reverse.csv"
