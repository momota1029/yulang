// Linux x86_64. Run in a private, single-threaded process with frame pointers.
// The handler writes instruction addresses only. Symbolize after the process exits.
use std::{
    arch::asm,
    env, fs,
    path::PathBuf,
    ptr,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
};
use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(pilot)]
const DEPTH: usize = 128;
#[cfg(not(pilot))]
const DEPTH: usize = 2048;
static ROOT: AtomicUsize = AtomicUsize::new(0);
static TAG: AtomicUsize = AtomicUsize::new(0);

extern "C" fn sample(_: libc::c_int, _: *mut libc::siginfo_t, ctx: *mut libc::c_void) {
    let tag = TAG.load(Relaxed);
    if tag == 0 {
        return;
    }
    // SAFETY: SA_SIGINFO supplies the interrupted registers. The timer targets
    // this thread only. Restrict reads to complete aligned frame records above
    // its interrupted RSP and below the live measure frame. A library without
    // frame pointers can break the chain. Reject non-ascending links.
    unsafe {
        let saved = *libc::__errno_location();
        let regs = &(*ctx.cast::<libc::ucontext_t>()).uc_mcontext.gregs;
        let mut fp = regs[libc::REG_RBP as usize] as usize;
        let mut low = regs[libc::REG_RSP as usize] as usize;
        let high = ROOT.load(Relaxed);
        let mut record = [0usize; DEPTH + 3];
        record[0] = tag;
        #[cfg(marked)]
        {
            record[0] |= yu_core::profile_scopes::ACTIVE.load(Relaxed) << 16;
        }
        record[3] = regs[libc::REG_RIP as usize] as usize;
        let mut n = 1;
        while fp != high {
            if n == DEPTH {
                record[2] = 1;
                break;
            }
            if fp < low || fp > high.saturating_sub(16) || fp % 8 != 0 {
                record[2] = 2;
                break;
            }
            let (previous, pc): (usize, usize);
            asm!(
                "mov {prev}, [{ptr}]",
                "mov {ret}, [{ptr} + 8]",
                ptr = in(reg) fp, prev = out(reg) previous, ret = out(reg) pc,
                options(nostack, readonly, preserves_flags)
            );
            // Saved PCs are return addresses, not the call instructions.
            record[3 + n] = pc.wrapping_sub(1);
            n += 1;
            low = fp + 16;
            fp = previous;
        }
        record[1] = n;
        let bytes = (3 + n) * 8;
        if libc::write(1, record.as_ptr().cast(), bytes) != bytes as isize {
            libc::_exit(2);
        }
        *libc::__errno_location() = saved;
    }
}

#[inline(never)]
fn measure(lib: &Prelude, files: &[(PathBuf, Arc<str>)]) {
    let root: usize;
    // SAFETY: the probe itself is compiled with -Cforce-frame-pointers=yes.
    unsafe { asm!("mov {}, rbp", out(reg) root, options(nostack, nomem, preserves_flags)) }
    ROOT.store(root, Relaxed);
    for window in 0..=3 {
        let rounds = if window == 0 { 1 } else { 24 };
        for _ in 0..rounds {
            for (i, (file, text)) in files.iter().enumerate() {
                TAG.store(100 * window + i + 1, Relaxed);
                drop(lib.check_at(text.clone(), Some(file), false).unwrap());
                TAG.store(0, Relaxed);
            }
        }
    }
}

fn main() {
    let lib = Prelude::standard().unwrap();
    let files: Vec<_> = env::args_os()
        .skip(1)
        .map(|p| {
            let text = Arc::<str>::from(fs::read_to_string(&p).unwrap());
            (PathBuf::from(p), text)
        })
        .collect();
    assert_eq!(files.len(), 43);
    // SAFETY: Linux x86_64 signal ABI. The timer is live only during measure.
    unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        assert_ne!(libc::dladdr(main as *const _, &mut info), 0);
        eprintln!("{}", info.dli_fbase as usize);
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = sample as *const () as usize;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_RESTART;
        assert_eq!(libc::sigemptyset(&mut action.sa_mask), 0);
        assert_eq!(libc::sigaction(libc::SIGPROF, &action, ptr::null_mut()), 0);
        let mut event: libc::sigevent = std::mem::zeroed();
        event.sigev_notify = libc::SIGEV_THREAD_ID;
        event.sigev_notify_thread_id = libc::gettid();
        event.sigev_signo = libc::SIGPROF;
        let mut timer = ptr::null_mut();
        assert_eq!(
            libc::timer_create(libc::CLOCK_THREAD_CPUTIME_ID, &mut event, &mut timer),
            0
        );
        let step = libc::timespec {
            tv_sec: 0,
            tv_nsec: 1_000_000,
        };
        let interval = libc::itimerspec {
            it_interval: step,
            it_value: step,
        };
        assert_eq!(libc::timer_settime(timer, 0, &interval, ptr::null_mut()), 0);
        measure(&lib, &files);
        assert_eq!(libc::timer_delete(timer), 0);
    }
}
