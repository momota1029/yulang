//! Compare the ordinary driver with one helper in the same process.
//! All workers stop at the end of this experiment.
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
use std::time::Instant;
use std::{env, fs, hint::black_box, path::Path, thread};
use yu_core::effect::nominal::syntax::script::experiment::{Input, Local, Output};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn pin(core: usize) {
    assert!(core < libc::CPU_SETSIZE as usize);
    // SAFETY: zero and set initialize a CPU set of exactly the requested size.
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        libc::CPU_SET(core, &mut set);
        assert_eq!(
            0,
            libc::sched_setaffinity(0, std::mem::size_of_val(&set), &set)
        );
    }
}

fn cpu() -> u128 {
    // SAFETY: on success clock_gettime initialized the whole timespec.
    unsafe {
        let mut t = std::mem::MaybeUninit::uninit();
        assert_eq!(
            0,
            libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, t.as_mut_ptr())
        );
        let t = t.assume_init();
        t.tv_sec as u128 * 1_000_000_000 + t.tv_nsec as u128
    }
}

fn recv<T>(r: &Receiver<T>, spins: usize) -> Option<T> {
    for _ in 0..spins {
        if let Ok(v) = r.try_recv() {
            return Some(v);
        }
        std::hint::spin_loop();
    }
    r.recv().ok()
}

type Request = (Input, usize);
struct Channel {
    request: SyncSender<Request>,
    response: Receiver<(Output, u128)>,
}

fn launch(core: usize) -> (Channel, thread::JoinHandle<()>) {
    let (request, input) = sync_channel::<Request>(1);
    let (output, response) = sync_channel(1);
    let spins = if env::var_os("YU_POLL").is_some() {
        512
    } else {
        0
    };
    let (started, ready) = sync_channel(0);
    let thread = thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || {
            pin(core);
            started.send(()).unwrap();
            while let Some((src, n)) = recv(&input, spins) {
                let start = Instant::now();
                let result = src.worker(0, n);
                output.send((result, start.elapsed().as_nanos())).unwrap();
            }
        })
        .unwrap();
    ready.recv().unwrap();
    (Channel { request, response }, thread)
}

struct ResultSet {
    local: Local,
    worker_ns: u128,
    wait_ns: u128,
    publish_ns: u128,
    bytes: usize,
}

// infer_linked_rows visits a group without internal edges in reverse order.
// The master checks the high indices first and installs the low ones last.
fn run(src: &Input, channel: Option<&Channel>, n: usize) -> ResultSet {
    let mut local = src.open(0, n);
    let Some(channel) = channel else {
        local.ordinary(0, n);
        return ResultSet {
            local,
            worker_ns: 0,
            wait_ns: 0,
            publish_ns: 0,
            bytes: 0,
        };
    };
    let k = (n / 2).max(1);
    channel.request.send((src.clone(), k)).unwrap();
    if n > k {
        local.ordinary(k, n - k);
    }
    let waiting = Instant::now();
    let (output, worker_ns) = recv(&channel.response, 512).unwrap();
    let wait_ns = waiting.elapsed().as_nanos();
    let publish = Instant::now();
    let bytes = output.site_bytes();
    local.install(output);
    ResultSet {
        local,
        worker_ns,
        wait_ns,
        publish_ns: publish.elapsed().as_nanos(),
        bytes,
    }
}

fn measure(name: &str, src: &Input, channel: &Channel, n: usize, verify_only: bool) {
    let expected = run(src, None, n).local.image();
    let start = Instant::now();
    let warm = run(src, Some(channel), n);
    eprintln!(
        "first {name} {n} {} {}",
        start.elapsed().as_nanos(),
        warm.worker_ns
    );
    let sizes = expected.0.iter().map(Vec::len).sum::<usize>();
    let actual = warm.local.image();
    assert!(expected.0 == actual.0, "different schemes for {name} {n}");
    assert_eq!(expected.1, actual.1);
    assert!(
        expected.2 == actual.2,
        "different decision sites for {name} {n}"
    );
    eprintln!("checked {name} {n} {sizes} {} {:?}", warm.bytes, actual.1);
    drop(warm);
    if verify_only {
        return;
    }
    let repeat = match n {
        1 => 512,
        64 => 32,
        _ => 1024 / n,
    };
    for pair in 0..=3 {
        for helper in [pair % 2 == 0, pair % 2 != 0] {
            let t = Instant::now();
            let c = cpu();
            let mut service = 0;
            let mut wait = 0;
            let mut publish = 0;
            for _ in 0..repeat {
                let result = black_box(run(src, helper.then_some(channel), n));
                service += result.worker_ns;
                wait += result.wait_ns;
                publish += result.publish_ns;
            }
            let process = cpu() - c;
            let elapsed = t.elapsed().as_nanos();
            println!(
                "{name},{n},{pair},{},{repeat},{elapsed},{process},{service},{wait},{publish}",
                helper as u8
            );
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let verify = args[1] == "verify";
    pin(args[2].parse().unwrap());
    if matches!(args[1].as_str(), "peak1" | "peak2") {
        let pair = (args[1] == "peak2").then(|| launch(args[3].parse().unwrap()));
        for file in &args[4..] {
            let src = Input::parse(fs::read_to_string(file).unwrap().into());
            for _ in 0..8 {
                drop(black_box(run(&src, pair.as_ref().map(|p| &p.0), 64)));
            }
        }
        if let Some((channel, thread)) = pair {
            drop(channel);
            thread.join().unwrap();
        }
        return;
    }
    let start = Instant::now();
    let (channel, thread) = launch(args[3].parse().unwrap());
    let startup = start.elapsed().as_nanos();
    eprintln!("launch {startup}");
    println!("name,n,pair,helper,repeat,elapsed,cpu,service,wait,publish");
    for file in &args[4..] {
        let name = Path::new(file).file_stem().unwrap().to_str().unwrap();
        let src = Input::parse(fs::read_to_string(file).unwrap().into());
        let sizes: &[usize] = if args[1] == "mid" {
            &[2, 4, 8, 16, 32]
        } else {
            &[1, 64]
        };
        for &n in sizes {
            measure(name, &src, &channel, n, verify);
        }
    }
    drop(channel);
    thread.join().unwrap();
}
