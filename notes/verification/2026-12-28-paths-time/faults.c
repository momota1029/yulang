// Independent Linux first-touch control. No Rust, allocator or Yulang calls
// in the measured writes. Print one aggregate per fresh 64 MiB mapping.
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

enum { PAGE = 4096, BLOCK = 2 << 20, N = 32, SIZE = BLOCK * N };
typedef long long number;

static number cpu(void) {
    struct timespec t;
    int rc = clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    assert(rc == 0);
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}

static struct rusage usage(void) {
    struct rusage u;
    int rc = getrusage(RUSAGE_SELF, &u);
    assert(rc == 0);
    return u;
}

static number us(struct timeval t) {
    return t.tv_sec * 1000000LL + t.tv_usec;
}

static void sample(int trial, int huge) {
    static unsigned char pages[SIZE / PAGE];
    number elapsed[N];
    void *p = mmap(NULL, SIZE + BLOCK, PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    assert(p != MAP_FAILED);
    uintptr_t base = ((uintptr_t)p + BLOCK - 1) & ~((uintptr_t)BLOCK - 1);
    volatile unsigned char *buf = (void *)base;
    int rc = madvise((void *)base, SIZE, huge ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
    assert(rc == 0);

    // A single byte at the start of each aligned 2 MiB block.
    struct rusage a = usage();
    for (int i = 0; i < N; ++i) {
        number start = cpu();
        buf[i * BLOCK] = 1;
        elapsed[i] = cpu() - start;
    }
    struct rusage b = usage();
    rc = mincore((void *)base, SIZE, pages);
    assert(rc == 0);
    number full_ns = 0, single_ns = 0;
    int full = 0;
    for (int i = 0; i < N; ++i) {
        int resident = 0;
        for (int j = 0; j < BLOCK / PAGE; ++j)
            resident += pages[i * (BLOCK / PAGE) + j] & 1;
        if (resident == 1) single_ns += elapsed[i];
        else {
            assert(huge && resident == BLOCK / PAGE);
            full_ns += elapsed[i];
            ++full;
        }
    }

    // Same total number of stores and bytes touched for both settings.
    struct rusage c = usage();
    number start = cpu();
    for (int i = 0; i < N; ++i)
        for (int j = PAGE; j < BLOCK; j += PAGE)
            buf[i * BLOCK + j] = 1;
    number rest = cpu() - start;
    struct rusage d = usage();
    rc = munmap(p, SIZE + BLOCK);
    assert(rc == 0);

    printf("%d,%d,%d,%lld,%lld,%lld,%lld,%lld,%ld,%ld,%ld\n", trial, huge, full,
           full_ns, single_ns, rest, us(b.ru_stime) - us(a.ru_stime),
           us(d.ru_stime) - us(c.ru_stime), b.ru_minflt - a.ru_minflt,
           d.ru_minflt - c.ru_minflt, (b.ru_majflt - a.ru_majflt) + (d.ru_majflt - c.ru_majflt));
}

int main(void) {
    assert(sysconf(_SC_PAGESIZE) == PAGE && prctl(PR_GET_THP_DISABLE, 0, 0, 0, 0) == 0);
    puts("trial,huge,full,full_ns,single_ns,rest_ns,first_sys_us,rest_sys_us,first_min,rest_min,major");
    for (int i = 0; i <= 24; ++i) {
        sample(i, i % 2);
        sample(i, 1 - i % 2);
    }
}
