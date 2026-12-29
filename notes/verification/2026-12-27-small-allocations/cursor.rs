//! Linux/glibc diagnostic for a non-PIE binary. Use nm on this exact binary.
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static START: AtomicUsize = AtomicUsize::new(0);
static END: AtomicUsize = AtomicUsize::new(0);
static HITS: AtomicUsize = AtomicUsize::new(0);

#[cfg(sites)]
static CALLERS: std::sync::Mutex<Vec<[usize; 10]>> = std::sync::Mutex::new(Vec::new());

pub fn begin() {
    #[cfg(sites)]
    CALLERS.lock().unwrap().reserve_exact(500_000);
    let mut args = std::env::args().skip(2);
    let mut hex = || usize::from_str_radix(&args.next().unwrap(), 16).unwrap();
    let start = hex();
    let size = hex();
    assert!(start > 0 && size > 0);
    // Load the unwinder before counting.
    let mut buf = [std::ptr::null_mut(); 10];
    assert!(trace(&mut buf) > 0);
    END.store(start.checked_add(size).unwrap(), Relaxed);
    START.store(start, Relaxed);
}

fn trace(buf: &mut [*mut libc::c_void; 10]) -> usize {
    // SAFETY: glibc writes at most buf.len() PCs to this live stack array.
    unsafe { libc::backtrace(buf.as_mut_ptr(), buf.len() as _) }.max(0) as usize
}

pub fn record() {
    let start = START.load(Relaxed);
    if start == 0 {
        return;
    }
    let range = start..END.load(Relaxed);
    let mut buf = [std::ptr::null_mut(); 10];
    let len = trace(&mut buf);
    // Return addresses point just past the call.
    if let Some(_index) = buf
        .iter()
        .take(len)
        .position(|&pc| range.contains(&(pc as usize).wrapping_sub(1)))
    {
        HITS.fetch_add(1, Relaxed);
        #[cfg(sites)]
        if let Ok(mut callers) = CALLERS.try_lock()
            && callers.len() < callers.capacity()
        {
            // The storage was allocated in begin(). No growing a Vec or
            // formatting a stack inside the allocator.
            let mut row = [0; 10];
            for (slot, &pc) in row.iter_mut().zip(buf.iter().take(len).skip(_index + 1)) {
                *slot = (pc as usize).wrapping_sub(1);
            }
            callers.push(row);
        }
    }
}

pub fn finish(total: usize) {
    START.store(0, Relaxed);
    println!("cursors {} {total}", HITS.load(Relaxed));
    #[cfg(sites)]
    {
        let mut callers = CALLERS.lock().unwrap();
        assert_eq!(callers.len(), HITS.load(Relaxed));
        callers.sort_unstable();
        for group in callers.chunk_by(|x, y| x == y) {
            print!("stack {}", group.len());
            for &pc in group[0].iter().take_while(|&&pc| pc != 0) {
                print!(" {pc:x}");
            }
            println!();
        }
    }
}
