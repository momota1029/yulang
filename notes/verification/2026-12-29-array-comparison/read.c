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
    assert(argc == 7);
    int op = atoi(argv[1]);
    static double x[N+3];
    static int64_t ids[N];
    for (int i = 0; i < N+3; ++i) x[i] = 0.25 * (i % 1021) - 112;
    for (int i = 0; i < N; ++i) ids[i] = (131071LL*i) % N;
    puts("ready");
    fflush(stdout);
    char line[32];
    while (fgets(line, sizeof(line), stdin)) {
        long long start = now();
        double *out = malloc(N * sizeof(*out));
        if (!out) abort();
        switch (op) {
        case 0:
            for (int i = 0; i < N; ++i) out[i] = x[i+1] - x[i];
            break;
        case 1:
            for (int i = 0; i < N; ++i) out[i] = x[i] - x[N-1-i];
            break;
        case 2:
            for (int i = 0; i < N; ++i) out[i] = x[ids[i]];
            break;
        default:
            abort();
        }
        // Escape the whole buffer before the clock read.
        __asm__ volatile ("" : : "r"(out) : "memory");
        long long ns = now() - start;
        int positions[] = {0, 1, 1020, N/2, N-1};
        for (int i = 0; i < 5; ++i) assert(out[positions[i]] == atof(argv[2+i]));
        printf("%lld\n", ns);
        fflush(stdout);
        free(out);
    }
}
