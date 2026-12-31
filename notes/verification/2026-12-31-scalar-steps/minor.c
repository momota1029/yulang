// Linux only. Replace the diagnostic CPU-time counter in cold.rs for this
// separate run. Leave the monotonic clock used by Instant untouched.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sys/resource.h>
#include <time.h>

static int (*real_time)(clockid_t, struct timespec *);

__attribute__((constructor)) static void init(void) {
    real_time = dlsym(RTLD_NEXT, "clock_gettime");
}

int clock_gettime(clockid_t id, struct timespec *t) {
    if (id != CLOCK_PROCESS_CPUTIME_ID) return real_time(id, t);
    struct rusage r;
    if (getrusage(RUSAGE_THREAD, &r)) return -1;
    t->tv_sec = 0;
    t->tv_nsec = r.ru_minflt;
    return 0;
}
