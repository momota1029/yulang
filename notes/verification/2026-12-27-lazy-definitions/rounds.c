// Use the same timestamps as before. Each round has two edits: the
// local edit has three clock pairs and its control has two. Yield only
// after both final timestamps. pairs.sh checks the boundaries afterwards.
#define clock_gettime sample_clock
#include "../2026-12-26-incremental-edges/clocks.c"
#undef clock_gettime

int clock_gettime(clockid_t id, struct timespec *t) {
    int result = sample_clock(id, t);
    if (!original || result || id != CLOCK_MONOTONIC) return result;
    unsigned i = atomic_load_explicit(&count, memory_order_relaxed) - 1;
    if (i > 120 || i % 10 != 0) return result;

    // The first timestamp starts the harness. The first process wakes
    // the second one at the end of each of its twelve rounds.
    int first = getenv("FIRST") != NULL;
    char token = 'x';
    if (i && (first || i < 120) && write(5, &token, 1) != 1) abort();
    if (i < 120 && (i || !first) && read(4, &token, 1) != 1) abort();
    return result;
}
