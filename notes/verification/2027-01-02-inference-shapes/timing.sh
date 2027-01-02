source "$E/timing.sh"
sed -i "s/\"seed\"/\"$variant\"/g" "$P/time.py"
sed -e "s/\"seed\"/\"$variant\"/g" "$U/summary.py" |sed "s/, \"equal\"//" >"$P/time-summary.py"
