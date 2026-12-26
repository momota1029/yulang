// Linux/glibc measurement helper for the single-test binaries in this note.
// Return the original clock result unchanged. Keep I/O outside timed regions.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static int (*original)(clockid_t, struct timespec *);
static struct stamp {
    unsigned thread;
    long long wall, cpu;
} stamps[65536];
static _Atomic unsigned count, threads;
static _Thread_local unsigned thread;

__attribute__((constructor)) static void start(void) {
    original = dlsym(RTLD_NEXT, "clock_gettime");
    if (!original) abort();
}

static long long ns(struct timespec t) {
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}

int clock_gettime(clockid_t id, struct timespec *t) {
    if (!original) return syscall(SYS_clock_gettime, id, t);
    int result = original(id, t);
    if (result == 0 && id == CLOCK_MONOTONIC) {
        struct timespec cpu;
        if (original(CLOCK_THREAD_CPUTIME_ID, &cpu) != 0) abort();
        if (!thread) thread = ++threads;
        unsigned i = count++;
        if (i >= sizeof(stamps) / sizeof(stamps[0])) abort();
        stamps[i] = (struct stamp){thread, ns(*t), ns(cpu)};
    }
    return result;
}

__attribute__((destructor)) static void finish(void) {
    FILE *out = fdopen(3, "w");
    if (!out) abort();
    unsigned end = count;
    for (unsigned i = 0; i < end; ++i)
        fprintf(out, "%u %lld %lld\n", stamps[i].thread, stamps[i].wall, stamps[i].cpu);
    if (fclose(out)) abort();
}
