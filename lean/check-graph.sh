#!/bin/sh
# Verify the generated passes, then read every result from the compiled resolver.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.MethodReplay Yulang.SequenceProbe Yulang.SequenceSlots \
  Yulang.FoldGraph Yulang.BranchInputs Yulang.SequenceCenters Yulang.WeakProducts Yulang.ColumnCaptures \
  Yulang.ProductWitness Yulang.ColumnPaths Yulang.SequencePartial Yulang.ComparisonInputs Yulang.WeakOperators Yulang.RoleArguments Yulang.PacketLayouts Yulang.RecursivePackets Yulang.TaggedRows Yulang.OptionalRows Yulang.EmptyColumns Yulang.VacantColumns Yulang.StoredDeclarations Yulang.StoredTrees Yulang.ReferenceCenters Yulang.CallbackProducts Yulang.OptionInputs Yulang.DisjointInputs Yulang.FieldInputs Yulang.CompanionInputs Yulang.ReturnedArguments Yulang.ReturnedLayouts Yulang.ReturnedViews Yulang.ClosureCopies Yulang.ProducerStages Yulang.EqualityInputs
lake env lean --trust=0 --run RunRustGraph.lean
file="$out/Graph.lean"
sequences="$out/Sequences.lean"
schemes="$out/Schemes.lean"
partial="$out/Partial.lean"
orders="$out/Orders.lean"
weak_operators="$out/WeakOperators.lean"
role_arguments="$out/RoleArguments.lean"
packets="$out/Packets.lean"
recursive_packets="$out/RecursivePackets.lean"
tagged_rows="$out/TaggedRows.lean"
optional_rows="$out/OptionalRows.lean"
empty_columns="$out/EmptyColumns.lean"
vacant_columns="$out/VacantColumns.lean"
stored_declarations="$out/StoredDeclarations.lean"
stored_trees="$out/StoredTrees.lean"
reference_centers="$out/ReferenceCenters.lean"
callback_products="$out/CallbackProducts.lean"
option_inputs="$out/OptionInputs.lean"
disjoint_inputs="$out/DisjointInputs.lean"
field_inputs="$out/FieldInputs.lean"
returned_arguments="$out/ReturnedArguments.lean"
returned_layouts="$out/ReturnedLayouts.lean"
returned_views="$out/ReturnedViews.lean"
closure_copies="$out/ClosureCopies.lean"
producer_stages="$out/ProducerStages.lean"
equality_inputs="$out/EqualityInputs.lean"
sources="$out/Sources.lean"
folds="$out/Folds.lean"
branches="$out/Branches.lean"
centers="$out/Centers.lean"
weak_products="$out/WeakProducts.lean"
column_paths="$out/ColumnPaths.lean"
product_witnesses="$out/ProductWitnesses.lean"
column_origins="$out/ColumnOrigins.lean"
column_applications="$out/ColumnApplications.lean"
YULANG_COLUMN_PATHS="$column_paths" \
YULANG_PRODUCT_WITNESSES="$product_witnesses" \
YULANG_COLUMN_APPLICATIONS="$column_applications" \
YULANG_COLUMN_ORIGINS="$column_origins" \
YULANG_WEAK_PRODUCTS="$weak_products" \
YULANG_CENTER_REPORT="$centers" YULANG_BRANCH_REPORT="$branches" \
YULANG_RECURSIVE_PACKETS="$recursive_packets" \
YULANG_TAGGED_ROWS="$tagged_rows" \
YULANG_OPTIONAL_ROWS="$optional_rows" \
YULANG_EMPTY_COLUMNS="$empty_columns" YULANG_VACANT_COLUMNS="$vacant_columns" YULANG_STORED_DECLARATIONS="$stored_declarations" \
YULANG_CALLBACK_PRODUCTS="$callback_products" \
YULANG_REFERENCE_CENTERS="$reference_centers" \
YULANG_STORED_TREES="$stored_trees" \
YULANG_OPTION_INPUTS="$option_inputs" \
YULANG_DISJOINT_INPUTS="$disjoint_inputs" \
YULANG_FIELD_INPUTS="$field_inputs" \
YULANG_RETURNED_ARGUMENTS="$returned_arguments" YULANG_RETURNED_LAYOUTS="$returned_layouts" YULANG_RETURNED_VIEWS="$returned_views" \
YULANG_PRODUCER_STAGES="$producer_stages" \
YULANG_CLOSURE_COPIES="$closure_copies" YULANG_EQUALITY_INPUTS="$equality_inputs" \
YULANG_ROLE_ARGUMENTS="$role_arguments" YULANG_WEAK_OPERATORS="$weak_operators" \
YULANG_PACKET_LAYOUTS="$packets" YULANG_ORDER_INPUTS="$orders" YULANG_PARTIAL_SEQUENCES="$partial" YULANG_FOLD_REPORT="$folds" \
YULANG_SEQUENCE_SCHEMES="$schemes" YULANG_SEQUENCE_SOURCES="$sources" YULANG_SEQUENCE_REPORT="$sequences" YULANG_GRAPH_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- recursive::graph check_sequence_views check_sequence_sources \
      check_fold_graphs check_branch_inputs check_sequence_centers check_weak_products check_column_origins \
      check_column_applications check_product_witnesses check_column_paths check_sequence_schemes check_partial_sequences check_comparison_sources check_weak_operators check_role_arguments check_packet_layouts check_recursive_packets check_tagged_rows check_optional_rows check_empty_columns check_vacant_columns check_stored_declarations check_stored_trees check_reference_centers check_callback_products check_option_inputs check_disjoint_inputs check_field_inputs check_returned_arguments check_returned_layouts check_returned_views check_closure_copies check_producer_stages check_equality_inputs
test "$(grep -c '^example : Partition.Replay.check .* = true := by decide +kernel' "$file")" -eq 7
test "$(grep -c '^example : MethodWave.Replay.check .* = true := by decide +kernel' "$file")" -eq 2
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 10
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS 7 partitions, 2 method updates, 10 altered measurements"
check_reports() {
  count=$(grep -c '^example : check .* = true := by decide +kernel' "$1")
  test "$count" -gt 0
  test "$(grep -c '^example : check .* = false := by decide +kernel' "$1")" -eq "$3"
  LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$1"
  echo "PASS $count $2 reports and $3 altered reports"
}
check_reports "$sequences" sequence 3
check_reports "$schemes" "sequence scheme" 5
check_reports "$partial" "partially applied sequence" 4
check_reports "$orders" "comparison input" 4
check_reports "$weak_operators" "weak operator" 5
check_reports "$role_arguments" "role argument" 4
check_reports "$packets" "packet layout" 2
check_reports "$recursive_packets" "recursive packet" 2
check_reports "$tagged_rows" "tagged row" 4
check_reports "$optional_rows" "optional row" 3
check_reports "$stored_declarations" "stored declaration" 2
check_reports "$stored_trees" "stored tree" 3
check_reports "$reference_centers" "reference center" 3
check_reports "$callback_products" "callback product" 3
check_reports "$vacant_columns" "vacant column" 4
check_reports "$empty_columns" "empty column" 3
check_reports "$option_inputs" "option input" 3
check_reports "$disjoint_inputs" "disjoint input" 3
check_reports "$field_inputs" "field input" 3
test "$(grep -c '^example : Yulang.CompanionInputs.Replay.check .* = true := by decide +kernel' "$field_inputs")" -ge 3
test "$(grep -c '^example : Yulang.CompanionInputs.Replay.check .* = false := by decide +kernel' "$field_inputs")" -eq 4
echo "PASS deferred companion reads and 4 altered reports"
check_reports "$returned_arguments" "returned argument" 4
check_reports "$returned_layouts" "returned layout" 4
check_reports "$returned_views" "returned view" 4
check_reports "$closure_copies" "closure copy" 4
check_reports "$producer_stages" "producer stage" 4
check_reports "$equality_inputs" "equality input" 3
test "$(grep -c '^example : check .* = true := by decide +kernel' "$sources")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$sources")" -eq 2
test "$(grep -c '^example : Yulang.SequenceSlots.check .* = true := by decide +kernel' "$sources")" -gt 0
test "$(grep -c '^example : Yulang.SequenceSlots.check .* = false := by decide +kernel' "$sources")" -eq 3
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$sources"
echo "PASS $(grep -c ' = true := by decide +kernel' "$sources") source and slot reports and 5 altered reports"
check_reports "$folds" fold 7
check_reports "$branches" branch 5
check_reports "$centers" center 3
check_reports "$weak_products" "weak product" 5
check_reports "$column_origins" "column origin" 8
check_reports "$column_applications" "column application" 4
check_reports "$product_witnesses" "product witness" 5
check_reports "$column_paths" "column path" 7
