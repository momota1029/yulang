// Disposable, single-threaded x86-64 Linux probe. Record PCs only during
// compilation and look up the symbols once the timer has been stopped.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <ucontext.h>

#define MAX_SAMPLES 200000
static volatile uintptr_t samples[MAX_SAMPLES];
static volatile sig_atomic_t modes[MAX_SAMPLES], n, mode;
static timer_t clock_id;

static void tick(int sig, siginfo_t *si, void *context) {
    (void)sig;
    (void)si;
    int i = n;
    if (mode && i < MAX_SAMPLES) {
        samples[i] = ((ucontext_t *)context)->uc_mcontext.gregs[REG_RIP];
        modes[i] = mode;
        n = i + 1;
    }
}

void sample_begin(void) {
    struct sigaction handler = {.sa_flags = SA_SIGINFO | SA_RESTART, .sa_sigaction = tick};
    if (sigaction(SIGALRM, &handler, NULL) || timer_create(CLOCK_MONOTONIC, NULL, &clock_id))
        abort();
    struct itimerspec spec = {{0, 43000}, {0, 43000}};
    if (timer_settime(clock_id, 0, &spec, NULL)) abort();
}

void set_mode(int m) { mode = m; }

void sample_end(void) {
    mode = 0;
    timer_delete(clock_id);
    Dl_info main_image, d;
    if (!dladdr(sample_begin, &main_image)) abort();
    for (int i = 0; i < n; i++) {
        if (!dladdr((void *)samples[i], &d)) continue;
        printf("%d %lx %s\n", modes[i], samples[i] - (uintptr_t)d.dli_fbase,
               d.dli_fbase == main_image.dli_fbase ? "self" :
               d.dli_sname ? d.dli_sname : "external");
    }
}
