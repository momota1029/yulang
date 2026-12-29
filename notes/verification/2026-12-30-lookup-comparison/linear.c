#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

static int64_t now(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time)) return -1;
    return time.tv_sec * INT64_C(1000000000) + time.tv_nsec;
}

static int64_t value(int64_t n) {
    int64_t a = 0, b = 1;
    for (int64_t i = 0; i < n; i++) {
        int64_t c = a + b;
        a = b;
        b = c;
    }
    return a;
}

int main(void) {
    int64_t xs[4111];
    for (int64_t i = 0; i < 4111; i++) xs[i] = 3 + (i*i*313 + 17*i) % 53;
    for (int p = 0; p < 15; p++) {
        int64_t a = now(), total = 0;
        int64_t keys[64] = {0}, results[64];
        for (int k = p; k < p + 4096; k++) {
            const int64_t x = xs[k];
            const int i = x & 63;
            if (keys[i] != x) {
                results[i] = value(x);
                keys[i] = x;
            }
            total += results[i];
        }
        int64_t b = now();
        if (a < 0 || b <= a) return 1;
        printf("%" PRId64 " %" PRId64 "\n", total, b-a);
    }
    return 0;
}
