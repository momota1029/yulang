from pathlib import Path
import sys
p = Path(sys.argv[1])
s = (p / 'alloc/probe.rs').read_text()
s = s[:s.index("fn main()")] + r'''
static ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn main() {
    let file = PathBuf::from(env::args_os().nth(1).unwrap());
    let lib = Prelude::standard().unwrap();
    let src: Arc<str> = fs::read_to_string(&file).unwrap().into();
    // SAFETY: dladdr writes one Dl_info on success for this live function.
    unsafe {
        let mut info = std::mem::zeroed::<libc::Dl_info>();
        assert_ne!(libc::dladdr(main as *const _, &mut info), 0);
        eprintln!("{}", info.dli_fbase as usize);
    }
    REQUESTS.store(0, Relaxed);
    BYTES.store(0, Relaxed);
    ON.store(true, Relaxed);
    drop(lib.check_at(src, Some(&file), false).unwrap());
    ON.store(false, Relaxed);
    eprintln!("{} {}", REQUESTS.load(Relaxed), BYTES.load(Relaxed));
}
'''
s=s.replace('    REQUESTS.fetch_add(1, Relaxed);', '''    let i = REQUESTS.fetch_add(1, Relaxed);
    if i % 53 == 0 && ON.load(Relaxed) {
        let mut stack = [0usize; 18];
        stack[0] = size;
        // SAFETY: 17 slots for the return addresses. stdout is a regular file.
        unsafe {
            libc::backtrace(stack.as_mut_ptr().add(1).cast(), 17);
            if libc::write(1, stack.as_ptr().cast(), 144) != 144 { libc::abort(); }
        }
    }''')
(p/'profile/probe.rs').write_text(s)
