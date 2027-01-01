// Linux x86_64 only. Sample the instruction in progress, without unwinding
// a potentially interrupted allocator. Stdout is a private regular file.
use std::{fs, path::Path, ptr, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

extern "C" fn tick(_: libc::c_int, _: *mut libc::siginfo_t, ctx: *mut libc::c_void) {
    // SAFETY: SA_SIGINFO supplies the interrupted thread's ucontext here.
    // Only async-signal-safe functions run in the handler.
    unsafe {
        let errno = *libc::__errno_location();
        let pc = (*ctx.cast::<libc::ucontext_t>()).uc_mcontext.gregs[libc::REG_RIP as usize];
        if libc::write(1, ptr::addr_of!(pc).cast(), 8) != 8 {
            libc::_exit(1);
        }
        *libc::__errno_location() = errno;
    }
}

fn main() {
    let lib = Prelude::standard().unwrap();
    let cases = [
        "examples/stats/stationarity.yu",
        "examples/stats/regression.yu",
        "examples/bioc/pcatools.yu",
    ]
    .map(|name| {
        (
            Path::new(name),
            Arc::<str>::from(fs::read_to_string(name).unwrap()),
        )
    });
    // SAFETY: Linux x86_64 signal ABI. All structs have initialized fields.
    // dladdr reads a live function address and fills the supplied buffer.
    unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        assert_ne!(libc::dladdr(main as *const _, &mut info), 0);
        eprintln!("{}", info.dli_fbase as usize);
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = tick as *const () as usize;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_RESTART;
        assert_eq!(libc::sigemptyset(&mut action.sa_mask), 0);
        assert_eq!(libc::sigaction(libc::SIGPROF, &action, ptr::null_mut()), 0);
        let step = libc::timeval {
            tv_sec: 0,
            tv_usec: 1000,
        };
        let timer = libc::itimerval {
            it_interval: step,
            it_value: step,
        };
        assert_eq!(
            libc::setitimer(libc::ITIMER_PROF, &timer, ptr::null_mut()),
            0
        );
    }
    for _ in 0..4 {
        for (path, text) in &cases {
            drop(lib.check_at(text.clone(), Some(path), false).unwrap());
        }
    }
    // SAFETY: a zero interval and initial value disarm the timer.
    unsafe {
        let off: libc::itimerval = std::mem::zeroed();
        assert_eq!(libc::setitimer(libc::ITIMER_PROF, &off, ptr::null_mut()), 0);
    }
}
