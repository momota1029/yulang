#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT

# Use the same imports and kernel settings as a normal build. Keep the
# output isolated so stale object files cannot hide an omitted import.
for item in lean-toolchain lakefile.toml lake-manifest.json Fresh.lean Fresh Yulang; do
  ln -s "$PWD/$item" "$out/$item"
done
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(cd "$out" && lake --no-cache build Fresh --wfail)
export LEAN_PATH="$out/.lake/build/lib/lean"
for src in Fresh/*.lean; do
  case "$src" in
    Fresh/Audit.lean|Fresh/IntervalExport.lean|Fresh/RecursiveExport.lean|\
    Fresh/HandlerExport.lean|Fresh/CaseExport.lean|Fresh/CallExport.lean) continue ;;
  esac
  if ! test -f "$LEAN_PATH/${src%.lean}.olean"; then
    echo "$src is missing from the imports of Fresh.lean" >&2
    exit 1
  fi
done
lean --trust=0 -DwarningAsError=true Fresh/Audit.lean
if [ "${1-}" = "--rust" ] || [ "${1-}" = "--jit" ]; then
  lean --trust=0 -o "$LEAN_PATH/Fresh/IntervalExport.olean" Fresh/IntervalExport.lean
  lean --trust=0 -o "$LEAN_PATH/Fresh/RecursiveExport.olean" Fresh/RecursiveExport.lean
  lean --trust=0 --run RunInterval.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_interval < "$out/mono.jsonl"
  lean --trust=0 --run RunMethods.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_methods < "$out/mono.jsonl"
  lean --trust=0 -o "$LEAN_PATH/Fresh/HandlerExport.olean" Fresh/HandlerExport.lean
  lean --trust=0 --run RunHandlers.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_handlers < "$out/mono.jsonl"
  lean --trust=0 --run RunTaskLifetime.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_tasks < "$out/mono.jsonl"
  lean --trust=0 --run RunMono.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  if [ "$1" = "--jit" ]; then
    cargo run --locked --quiet -p yu-core --features jit --example check_mono < "$out/mono.jsonl"
  else
    cargo run --locked --quiet -p yu-core --example check_mono < "$out/mono.jsonl"
  fi
  lean --trust=0 --run RunLogic.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  if [ "$1" = "--jit" ]; then
    cargo run --locked --quiet -p yu-core --features jit --example check_logic < "$out/mono.jsonl"
  else
    cargo run --locked --quiet -p yu-core --example check_logic < "$out/mono.jsonl"
  fi
  lean --trust=0 -o "$LEAN_PATH/Fresh/CallExport.olean" Fresh/CallExport.lean
  lean --trust=0 --run RunCalls.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_calls < "$out/mono.jsonl"
  lean --trust=0 --run RunNominal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_calls -- nominal < "$out/mono.jsonl"
  lean --trust=0 --run RunFields.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --example check_fields < "$out/mono.jsonl"
  lean --trust=0 --run RunLocal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  features=syntax
  if [ "$1" = "--jit" ]; then features=syntax,jit; fi
  # In the other direction, verify the actual inferred row and value
  # edges from the compiler and the answers returned by the Rust VM.
  YULANG_COLLECTOR_REPORT="$out/Collector.lean" cargo test --locked --quiet -p yu-core \
    --lib --features "$features" check_collector_graphs
  lean --trust=0 -DwarningAsError=true "$out/Collector.lean"
  cargo run --locked --quiet -p yu-core --features "$features" --example run_local -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunFatal.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_local -- --check-fatal < "$out/mono.jsonl"
  lean --trust=0 -o "$LEAN_PATH/Fresh/CaseExport.olean" Fresh/CaseExport.lean
  lean --trust=0 --run RunCases.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_cases -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunDynamic.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_dynamic -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunInstances.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_dynamic -- --check-instances < "$out/mono.jsonl"
  lean --trust=0 --run RunScalar.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_scalar -- --check < "$out/mono.jsonl"
  lean --trust=0 --run RunUnion.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_program -- --check < "$out/mono.jsonl"
  lean --trust=0 -DwarningAsError=true --run RunConsumers.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_program -- --check-consumers < "$out/mono.jsonl"
  lean --trust=0 -DwarningAsError=true --run RunLists.lean > "$out/mono.jsonl" || {
    cat "$out/mono.jsonl" >&2
    exit 1
  }
  cargo run --locked --quiet -p yu-core --features "$features" --example run_program -- --check-lists < "$out/mono.jsonl"
fi
