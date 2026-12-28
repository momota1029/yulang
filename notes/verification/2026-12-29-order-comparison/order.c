#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { N = 65536 };
static double x[N];

static long long now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (long long)t.tv_sec * 1000000000 + t.tv_nsec;
}

// qsort need not preserve ties. Use original position as the final key.
static int by_value(const void *a, const void *b) {
    size_t i = *(const size_t *)a, j = *(const size_t *)b;
    if (x[i] < x[j]) return -1;
    if (x[i] > x[j]) return 1;
    return (i > j) - (i < j);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    FILE *values = fopen(argv[1], "r"), *ids = fopen(argv[2], "r");
    assert(values && ids);
    static size_t expected[N];
    for (size_t i = 0; i < N; ++i) {
        if (fscanf(values, "%lf", &x[i]) != 1 || fscanf(ids, "%zu", &expected[i]) != 1) abort();
    }
    fclose(values);
    fclose(ids);
    puts("ready");
    fflush(stdout);
    char line[128];
    while (fgets(line, sizeof line, stdin)) {
        long long start = now();
        size_t *out = malloc(N * sizeof(*out));
        if (!out) abort();
        for (size_t i = 0; i < N; ++i) out[i] = i;
        qsort(out, N, sizeof(*out), by_value);
        long long elapsed = now() - start;
        for (size_t i = 0; i < N; ++i) assert(out[i] == expected[i]);
        free(out);
        printf("%lld\n", elapsed);
        fflush(stdout);
    }
}
