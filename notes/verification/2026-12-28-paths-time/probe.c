// Linux only. Link to a disposable math_pdf through --wrap=madvise.
// Read procfs outside the measured interval. The VM counters are host-wide.
#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

typedef long long number;
static _Atomic number calls, hint_bytes, discard_bytes, advice_ns;

static number ns(clockid_t clock) {
    struct timespec t;
    int rc = clock_gettime(clock, &t);
    assert(rc == 0);
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}

extern int __real_madvise(void *, size_t, int);
#ifdef PATHS_ARENA
#include "arena.h"
#endif

int __wrap_madvise(void *addr, size_t size, int advice) {
    int saved = errno;
    number start = ns(CLOCK_MONOTONIC);
    errno = saved;
    int rc = __real_madvise(addr, size, advice);
    saved = errno;
    advice_ns += ns(CLOCK_MONOTONIC) - start;
    calls++;
    if (rc == 0 && advice == MADV_HUGEPAGE) {
        hint_bytes += size;
#ifdef PATHS_ARENA
        track(addr, size);
#endif
    }
    if (rc == 0 && (advice == MADV_DONTNEED || advice == MADV_FREE))
        discard_bytes += size;
    errno = saved;
    return rc;
}

static char buffer[32768];
static void load(const char *path) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    assert(fd >= 0);
    size_t used = 0;
    for (;;) {
        ssize_t n = read(fd, buffer + used, sizeof buffer - 1 - used);
        assert(n >= 0);
        if (!n) break;
        used += (size_t)n;
        assert(used < sizeof buffer - 1);
    }
    close(fd);
    buffer[used] = 0;
}

static number value(const char *key) {
    const char *p = strstr(buffer, key);
    assert(p);
    return strtoll(p + strlen(key), NULL, 10);
}

struct memory {
    number rss, anon, huge, swap, compact, success, faults, fallback, scan;
    number swap_in, swap_out, pressure;
};

static struct memory memory(void) {
    struct memory m;
    load("/proc/self/smaps_rollup");
    m.rss = value("\nRss:");
    m.anon = value("\nAnonymous:");
    m.huge = value("\nAnonHugePages:");
    m.swap = value("\nSwap:");
    load("/proc/vmstat");
    m.compact = value("\ncompact_stall ");
    m.success = value("\ncompact_success ");
    m.faults = value("\nthp_fault_alloc ");
    m.fallback = value("\nthp_fault_fallback ");
    m.scan = value("\npgscan_direct ");
    m.swap_in = value("\npswpin ");
    m.swap_out = value("\npswpout ");
    load("/proc/pressure/memory");
    m.pressure = value(" total="); // first line, "some"
    return m;
}

struct counters {
    struct rusage usage;
    number cpu_ns, wait_ns, calls, hint_bytes, discard_bytes, advice_ns;
    int core;
};

static struct counters counters(void) {
    struct counters c;
    load("/proc/self/schedstat");
    char *second;
    strtoll(buffer, &second, 10);
    c.wait_ns = strtoll(second, NULL, 10);
    c.core = sched_getcpu();
    c.calls = calls;
    c.hint_bytes = hint_bytes;
    c.discard_bytes = discard_bytes;
    c.advice_ns = advice_ns;
    int rc = getrusage(RUSAGE_SELF, &c.usage);
    assert(rc == 0);
    c.cpu_ns = ns(CLOCK_PROCESS_CPUTIME_ID);
    return c;
}

static number us(struct timeval t) {
    return t.tv_sec * 1000000LL + t.tv_usec;
}

static struct memory m0;
static struct counters c0;

void paths_start(void) {
#ifdef PATHS_ARENA
    prepare();
#endif
    m0 = memory();
    c0 = counters();
}

void paths_end(void) {
    struct counters c = counters();
    struct memory m = memory();
    fprintf(stderr, "paths_probe");
    #define SHOW(key, expression) fprintf(stderr, " " #key "=%lld", (number)(expression))
    SHOW(core0, c0.core);
    SHOW(core1, c.core);
    SHOW(thp_disabled, prctl(PR_GET_THP_DISABLE, 0, 0, 0, 0));
    SHOW(user_us, us(c.usage.ru_utime) - us(c0.usage.ru_utime));
    SHOW(system_us, us(c.usage.ru_stime) - us(c0.usage.ru_stime));
    SHOW(cpu_ns, c.cpu_ns - c0.cpu_ns);
    SHOW(wait_ns, c.wait_ns - c0.wait_ns);
    SHOW(minflt, c.usage.ru_minflt - c0.usage.ru_minflt);
    SHOW(majflt, c.usage.ru_majflt - c0.usage.ru_majflt);
    SHOW(voluntary, c.usage.ru_nvcsw - c0.usage.ru_nvcsw);
    SHOW(involuntary, c.usage.ru_nivcsw - c0.usage.ru_nivcsw);
    SHOW(rss0_kib, m0.rss);
    SHOW(rss1_kib, m.rss);
    SHOW(anon0_kib, m0.anon);
    SHOW(anon1_kib, m.anon);
    SHOW(huge0_kib, m0.huge);
    SHOW(huge1_kib, m.huge);
    SHOW(swap_kib, m.swap - m0.swap);
    SHOW(advice_count, c.calls - c0.calls);
    SHOW(advice_ns, c.advice_ns - c0.advice_ns);
    SHOW(hint0_kib, c0.hint_bytes / 1024);
    SHOW(hint1_kib, c.hint_bytes / 1024);
    SHOW(discard_kib, (c.discard_bytes - c0.discard_bytes) / 1024);
    SHOW(vm_compact, m.compact - m0.compact);
    SHOW(vm_success, m.success - m0.success);
    SHOW(vm_alloc, m.faults - m0.faults);
    SHOW(vm_fallback, m.fallback - m0.fallback);
    SHOW(vm_scan, m.scan - m0.scan);
    SHOW(vm_in, m.swap_in - m0.swap_in);
    SHOW(vm_out, m.swap_out - m0.swap_out);
    SHOW(vm_pressure_us, m.pressure - m0.pressure);
#ifdef PATHS_ARENA
    resident1 = resident(0);
    SHOW(arena_changed, changed);
    SHOW(switch_ns, switch_ns);
    SHOW(arena0_kib, resident0);
    SHOW(arena1_kib, resident1);
    SHOW(first_blocks, first_blocks);
#endif
    #undef SHOW
    fputc('\n', stderr);
}
