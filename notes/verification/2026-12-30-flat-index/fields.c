#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <time.h>

struct pair { int64_t a, b; };
struct four { int64_t a,b,c,d; };
struct row {
    struct pair position;
    int64_t key;
    const char *name;
    struct four more, tail;
};

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

__attribute__((noinline)) static int64_t sum(void) {
    struct row items[1536];
    for (int i=0;i<1536;i++)
        items[i] = (struct row){{i,i+1},i+1,"a",{i,i+2,i,i+3},{i,i+4,i,i+5}};
    // The compiler must keep the work across trials and passes.
    int64_t total = 0;
    for (int turn=0;turn<32;turn++) {
        __asm__ volatile ("" : : "r"(items) : "memory");
        for (int i=0;i<1536;i++)
            total += items[i].key;
    }
    return total;
}

int main(void) {
    for (int trial=0;trial<=15;trial++) {
        uint64_t start = now();
        int64_t v = sum();
        printf("%d\t%llu\t%lld\n",trial,(unsigned long long)(now()-start),(long long)v);
    }
}
