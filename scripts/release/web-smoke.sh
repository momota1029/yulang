#!/usr/bin/env bash
# Exercise a moved release outside the checkout without any helper on PATH.
set -euo pipefail
bin_dir="$(cd "$(dirname "$1")" && pwd)"
bin="$bin_dir/$(basename "$1")"
ext=""
if [[ "$bin" == *.exe ]]; then ext=".exe"; fi
for name in yumark-app math_pdf; do
  test -s "$bin_dir/$name$ext"
done
examples="$(cd "$2" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/no-tools"
cp "$examples/web/variance.yu" "$work/button app.yu"
cp "$examples/web/latency.yu" "$work/free input.yu"
cp -R "$examples/paper" "$work/article"
cd "$work"
unset YULANG_ROOT WIZER MATH_PDF YUMARK_WEB_RUNTIME YUMARK_PAPER_RUNTIME
export YULANG_CACHE=off
PATH="$work/no-tools" "$bin" --help | grep -F 'yulang web' >/dev/null
# A bare copy must not run a different version from the search path.
cp "$bin" "solo$ext"
if PATH="$bin_dir" "$work/solo$ext" web --help >lookup.log 2>&1; then
  echo "release smoke: used an unrelated application host" >&2
  exit 1
fi
grep -Fq 'yumark-app' lookup.log
logs="$examples/config-file-text"
PATH="$work/no-tools" "$bin" run "$logs/slowest.yu" -- "$logs/access.txt" > summary
grep -Fq 'requests=3 total=120ms peak=72ms /api/orders' summary
latency="$logs/latency"
for file in README.md build.sh check.sh curve.yu interval.yu; do test -s "$latency/$file"; done
PATH="$work/no-tools" "$bin" run "$latency/bins.yu" -- "$latency/a.txt" "$latency/b.txt" > bins.txt
grep -Fq '41|9|638' bins.txt
grep -Fq '42|6|515' bins.txt
grep -Fq '100|2|218' bins.txt
PATH="$work/no-tools" "$bin" run "$logs/errors.yu" -- "$logs/events.txt" > errors
grep -Fq '10:01  東京|注文失敗' errors
grep -Fq 'errors=2' errors
# Text from a file remains text even when it occupies the entire paragraph.
printf '%s\r\n' '09:59|INFO|ERROR|skip' '10:01|ERROR|東京|<b>A & B</b>' > events.txt
PATH="$work/no-tools" "$bin" run "$logs/report.yu" -- "$logs/access.txt" events.txt > report.html
grep -Fq '/api/orders' report.html
grep -Fq '東京|&lt;b&gt;A &amp; B&lt;/b&gt;' report.html
if grep -Fq '<b>' report.html; then echo "release smoke: raw markup in log" >&2; exit 1; fi
PATH="$work/no-tools" "$bin" web --precompute "button app.yu"
grep -Fq 'data-next=' "button app.html"
PATH="$work/no-tools" "$bin" web --external-js --precompute "button app.yu" "hosted.html"
grep -Fq '<script src="yumark-events-' hosted.html
for script in yumark-events-*.js; do
  test -s "$script"
  grep -Fq "$script" hosted.html
done
PATH="$work/no-tools" "$bin" web "free input.yu" -o "interactive app.html"
grep -Fq 'GET /api/users' "interactive app.html"
for script in yumark-code-*.js yumark-app-*.js; do
  test -s "$script"
  grep -Fq "$script" "interactive app.html"
done
if [[ -d "$bin_dir/../share/yulang/fonts" ]]; then
  unset YUMARK_FONTS
  PATH="$work/no-tools" "$bin" paper --strip-source "article/panel.yu" "paper.html" "n = 2" "n = 100"
  grep -Fq '<nav data-choices' paper.html
  grep -Fq '<svg' paper.html
  PATH="$work/no-tools" "$bin" paper --strip-source article/projection.yu -o projection.html
  grep -Fq 'data-bounded' projection.html
  grep -Fq 'name="d" min="2" max="16" value="10"' projection.html
  grep -Fq 'name="k" min="1" max="10" value="4"' projection.html
  grep -Fq "data-paper-example='d=7&amp;k=3'" projection.html
  grep -Fq '<script type="application/octet-stream" data-paper-rest="0">' projection.html
  if grep -Eq '<script src=| data-variants=' projection.html; then
    echo "unexpected external dependency in the one-file paper" >&2
    exit 1
  fi
  mkdir lazy
  PATH="$work/no-tools" "$bin" paper --strip-source --external-js --lazy-data article/rectangle.yu -o lazy/rectangle.html
  grep -Fq 'data-variants="yumark-choices-' lazy/rectangle.html
  grep -Fq '<script src="yumark-events-' lazy/rectangle.html
  for script in lazy/yumark-events-*.js lazy/yumark-choices-*.js; do
    test -s "$script"
    grep -Fq "${script#lazy/}" lazy/rectangle.html
  done
  PATH="$work/no-tools" "$bin" paper --strip-source --slider "41 ms" "article/threshold.yu" threshold.html "41 ms" "42 ms"
  grep -Fq 'aria-valuetext="41 ms"' threshold.html
  grep -Fq '<mfrac>' threshold.html
  cp "$latency/curve.yu" curve.yu
  PATH="$work/no-tools" "$bin" paper --strip-source --slider "41 ms" curve.yu curve.html "41 ms" "42 ms"
  grep -Fq 'aria-valuetext="41 ms"' curve.html
  grep -Fq '<mfrac>' curve.html
  cp "$latency/interval.yu" interval.yu
  PATH="$work/no-tools" "$bin" paper --strip-source interval.yu -o interval.html
  grep -Fq "data-paper-example='a=41&amp;b=41'" interval.html
  grep -Fq '<mn>168</mn>' interval.html
  mkdir live
  PATH="$work/no-tools" "$bin" paper --strip-source --input "下限=limit.txt" --input requests.txt --preset 42 --preset 50 article/response.yu live/response.html
  grep -Fq '<section data-paper-input hidden' live/response.html
  grep -Fq 'GET /api/users' live/response.html
  grep -Fq 'packedPresets' live/response.html
  grep -Fq '<mfrac>' live/response.html
  for script in live/yumark-code-*.js live/yumark-paper-*.js; do
    test -s "$script"
    grep -Fq "${script#live/}" live/response.html
  done
  # Only the checked code is shared. Each run must still read its own file.
  renderer="$bin_dir/math_pdf$ext"
  mkdir -p frames/{0,1}
  for i in 0 1; do
    printf '%s ms' "$((41+i))" > "frames/$i/yumark-choice.txt"
    (cd "frames/$i" && PATH="$work/no-tools" "$renderer" --html "$work/article/threshold.yu" reference.html)
  done
  (cd frames && PATH="$work/no-tools" "$renderer" --html-series 2 "$work/article/threshold.yu" page.html) > series.log
  grep -Fq '"reused":true' series.log
  for i in 0 1; do cmp "frames/$i/reference.html" "frames/$i/page.html"; done
  cp threshold.html previous.html
  if PATH="$work/no-tools" "$bin" paper article/threshold.yu threshold.html "41 ms" "81 ms" 2>failure.log; then
    echo "release smoke: accepted an invalid second choice" >&2
    exit 1
  fi
  grep -Fq 'choice 1' failure.log
  cmp previous.html threshold.html
fi
echo "release smoke: HTML publication without development tools ok"
