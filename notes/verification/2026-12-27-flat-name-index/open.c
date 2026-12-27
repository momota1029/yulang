// The driver makes three consecutive pairs of monotonic clock calls per line.
#define clock_gettime saved_time
#include "../2026-12-26-incremental-edges/clocks.c"
#undef clock_gettime
#include <valgrind/callgrind.h>

int clock_gettime(clockid_t id, struct timespec *t) {
    if (id != CLOCK_MONOTONIC || !original || count < 6)
        return saved_time(id, t);
    if (count % 2 == 1) {
        CALLGRIND_TOGGLE_COLLECT;
        CALLGRIND_DUMP_STATS;
        return saved_time(id, t);
    }
    int result = saved_time(id, t);
    CALLGRIND_TOGGLE_COLLECT;
    return result;
}
