#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { N = 200000 };

static long long now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (long long)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    int op = atoi(argv[1]);
    double expected = strtod(argv[2], NULL);
    static double x[N];
    for (int i = 0; i < N; ++i) x[i] = 0.25 * (i % 1021) - 112.0;
    puts("ready");
    fflush(stdout);
    char line[128];
    while (fgets(line, sizeof line, stdin)) {
        long long start = now();
        int64_t total = 0;
        double value = 17.0;
        if (op == 0) {
            for (int i = 0; i < N; ++i) total += x[i] > 0.0;
        } else if (op == 1) {
            total = 17;
            for (int i = 0; i < N; ++i) if (x[i] > 0.0) total += i;
        } else {
            for (int i = 0; i < N; ++i) if (x[i] > 0.0) value += x[i];
        }
        double result = op == 2 ? value : (double)total;
        __asm__ volatile ("" : : "m"(result) : "memory");
        long long elapsed = now() - start;
        assert(result == expected);
        printf("%lld\n", elapsed);
        fflush(stdout);
    }
}
