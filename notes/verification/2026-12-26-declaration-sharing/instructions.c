// Count only the inspect_edit intervals of paired_declaration_parse.
// Check the selected clock pairs against the test's printed samples.
#define clock_gettime saved_time
#include "../2026-12-26-incremental-edges/clocks.c"
#undef clock_gettime
#include <valgrind/callgrind.h>

int clock_gettime(clockid_t id, struct timespec *t) {
    if (id != CLOCK_MONOTONIC || !original)
        return saved_time(id, t);

    // One harness clock, then 40 clocks per insertion point. Skip
    // the warm-up and both independent surface-only measurements.
    unsigned i = count;
    unsigned k = i > 0 && i <= 120 ? (i - 1) % 40 : 0;
    switch (k) {
    case 11: case 15: case 21: case 27: case 31: case 35:
        CALLGRIND_TOGGLE_COLLECT;
        CALLGRIND_DUMP_STATS;
    }
    int result = saved_time(id, t);
    switch (k) {
    case 10: case 14: case 20: case 26: case 30: case 34:
        CALLGRIND_TOGGLE_COLLECT;
    }
    return result;
}
