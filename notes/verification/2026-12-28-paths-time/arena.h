// Second experiment only. A single successful 1 GiB MADV_HUGEPAGE precedes
// the timer on this host. Fail rather than change a different mapping.
#include <stdint.h>
#define REGION (1UL << 30)
#define BLOCK (2UL << 20)
#define PAGE 4096UL
static _Atomic(void *) arena;
static _Atomic number hints;
static number changed, switch_ns, resident0, resident1, first_blocks;
static unsigned char pages[REGION / PAGE];
static unsigned char seen[REGION / BLOCK];

static void track(void *addr, size_t size) {
    hints++;
    if (size == REGION) arena = addr;
}

static number resident(int at_start) {
    int rc = mincore(arena, REGION, pages);
    assert(rc == 0);
    number count = 0;
    for (size_t i = 0; i < REGION / PAGE; ++i) {
        if (!(pages[i] & 1)) continue;
        ++count;
        size_t block = i / (BLOCK / PAGE);
        if (!seen[block] && !at_start) ++first_blocks;
        seen[block] = 1;
    }
    return count * (PAGE / 1024);
}

static void prepare(void) {
    assert(sysconf(_SC_PAGESIZE) == PAGE && hints == 1 && arena != NULL);
    assert((uintptr_t)arena % BLOCK == 0);
    FILE *maps = fopen("/proc/self/maps", "r");
    assert(maps);
    char line[512];
    uintptr_t next = (uintptr_t)arena, end = next + REGION;
    while (fgets(line, sizeof line, maps)) {
        unsigned long lo, hi;
        if (sscanf(line, "%lx-%lx", &lo, &hi) != 2) continue;
        if (lo <= next && hi > next) {
            assert(strstr(line, "[anon:mimalloc]"));
            next = hi;
            if (next >= end) break;
        }
    }
    fclose(maps);
    assert(next >= end);
    resident0 = resident(1);
    if (getenv("PATHS_DENY_ARENA_THP")) {
        number start = ns(CLOCK_MONOTONIC);
        int rc = __real_madvise(arena, REGION, MADV_NOHUGEPAGE);
        switch_ns = ns(CLOCK_MONOTONIC) - start;
        assert(rc == 0);
        changed = 1;
    }
}
