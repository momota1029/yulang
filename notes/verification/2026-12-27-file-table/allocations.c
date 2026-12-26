// Linux/glibc only. Count calls on the test thread between the same clock
// samples as paired_declaration_parse. Do not time this instrumented binary.
#define clock_gettime saved_time
#include "../2026-12-26-incremental-edges/clocks.c"
#undef clock_gettime

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

struct totals {
    uint64_t alloc, zeroed, resize, release, bytes;
};
static _Thread_local struct totals current __attribute__((tls_model("initial-exec")));
static struct totals samples[sizeof(stamps) / sizeof(stamps[0])];

void *malloc(size_t n) {
    ++current.alloc;
    current.bytes += n;
    return __libc_malloc(n);
}

void *calloc(size_t count, size_t n) {
    ++current.zeroed;
    current.bytes += count * n;
    return __libc_calloc(count, n);
}

void *realloc(void *p, size_t n) {
    ++current.resize;
    current.bytes += n;
    return __libc_realloc(p, n);
}

void free(void *p) {
    if (p) ++current.release;
    __libc_free(p);
}

int clock_gettime(clockid_t id, struct timespec *t) {
    // The single-test harness has no overlapping clock readers. Validate
    // the interval order against the saved elapsed and thread CPU times.
    unsigned i = count;
    int result = saved_time(id, t);
    if (result == 0 && id == CLOCK_MONOTONIC && original) {
        if (count != i + 1) abort();
        samples[i] = current;
    }
    return result;
}

__attribute__((destructor)) static void write_counts(void) {
    FILE *out = fdopen(4, "w");
    if (!out) abort();
    unsigned end = count;
    for (unsigned i = 0; i < end; ++i) {
        struct totals s = samples[i];
        fprintf(out, "%lu %lu %lu %lu %lu\n",
                s.alloc, s.zeroed, s.resize, s.release, s.bytes);
    }
    if (fclose(out)) abort();
}
