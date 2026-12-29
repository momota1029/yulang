// The same stable permutation as the Yuami numeric fast path, specialized
// for an input length divisible by four and a single strict comparison.
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { N = 200000 };
_Static_assert(N % 4 == 0, "whole blocks");

static long long ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (long long)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(void) {
    static double x[N];
    static int order[16][8];
    for (int i = 0; i < N; ++i) x[i] = 0.25 * ((7919 * i) % 16381) - 1024.0;
    for (int m = 0; m < 16; ++m) {
        int n = 0;
        for (int j = 0; j < 4; ++j) {
            if (m & (1 << j)) {
                order[m][n++] = 2 * j;
                order[m][n++] = 2 * j + 1;
            }
        }
    }
    puts("ready");
    fflush(stdout);
    char line[32];
    while (fgets(line, sizeof(line), stdin)) {
        long long start = ns();
        double *out = malloc(N * sizeof(*out));
        if (!out) abort();
        int n = 0;
        __m256d y = _mm256_set1_pd(750.0);
        for (int i = 0; i < N; i += 4) {
            __m256d row = _mm256_loadu_pd(x + i);
            int m = _mm256_movemask_pd(_mm256_cmp_pd(row, y, _CMP_GT_OQ));
            __m256i key = _mm256_loadu_si256((const __m256i *)order[m]);
            __m256i v = _mm256_permutevar8x32_epi32(_mm256_castpd_si256(row), key);
            _mm256_storeu_pd(out + n, _mm256_castsi256_pd(v));
            n += __builtin_popcount((unsigned)m);
        }
        long long elapsed = ns() - start;
        assert(n == 113350 && out[0] == 955.75 && out[1] == 2935.5 && out[2] == 820.0);
        assert(out[n / 2] == 1400.5 && out[n - 1] == 1845.25);
        printf("%lld\n", elapsed);
        fflush(stdout);
        free(out);
    }
}
