// C can leave unused slots uninitialized. The logical prefix is [0, n).
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { N = 200000 };

static long long ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (long long)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(void) {
    static double x[N];
    for (int i = 0; i < N; ++i) x[i] = 0.25 * ((7919 * i) % 16381) - 1024.0;
    puts("ready");
    fflush(stdout);
    char line[32];
    while (fgets(line, sizeof(line), stdin)) {
        long long start = ns();
        double *out = malloc(N * sizeof(*out));
        if (!out) abort();
        int n = 0;
        for (int i = 0; i < N; ++i) {
            out[n] = x[i];
            n += x[i] > 750.0;
        }
        long long elapsed = ns() - start;
        assert(n == 113350 && out[0] == 955.75 && out[1] == 2935.5 && out[2] == 820.0);
        assert(out[n / 2] == 1400.5 && out[n - 1] == 1845.25);
        printf("%lld\n", elapsed);
        fflush(stdout);
        free(out);
    }
}
