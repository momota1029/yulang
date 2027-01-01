#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

extern int64_t small(void), large(void);

static int64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(void) {
    for (int n = 64; n <= 4096; n *= 64) {
        for (int k = -16; k < 31; ++k) {
            int64_t begin = now();
            int64_t value = n == 64 ? small() : large();
            int64_t elapsed = now() - begin;
            printf("%d %d %" PRId64 " %" PRId64 "\n", n, k, elapsed, value);
        }
    }
}
