#include <stdint.h>

static int64_t walk(int64_t n, int64_t a, int64_t b) {
    if (n == 0) return b;
    return walk(n - 1, a + n, b + a);
}

int64_t small(void) {
    int64_t s = 0;
    for (int i = 0; i < 256; ++i) s += walk(64, i, 5);
    return s;
}

int64_t large(void) {
    int64_t s = 0;
    for (int i = 0; i < 256; ++i) s += walk(4096, i, 5);
    return s;
}
