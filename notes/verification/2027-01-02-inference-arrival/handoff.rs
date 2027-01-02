//! Build on 64-bit Linux with `rustc --edition 2024 -O handoff.rs`.
//! Run `./handoff MAIN_CPU HELPER_CPU COLD_FILE WARM_FILE` with distinct logical CPUs.
//! Each line contains two unsigned decimal port IDs. A blank line closes one
//! component, even an empty one. EOF closes any remaining nonempty component.
//!
//! This measures handing off borrowed, already collected slices and waiting
//! once per component. It excludes collecting, copying and solving constraints.
//! Both paths read every edge and apply the same checksum in the same batches.
//! Both policies block on the first batch of each replay. During a replay
//! "spin" polls up to 512 times before blocking on each subsequent batch
//! and on every component acknowledgement. Sends are unchanged.
//! Wall and whole-process CPU deltas are offload minus direct. A normalized
//! delta includes the fences and scheduling, even for empty components.

#[cfg(not(all(target_os = "linux", target_pointer_width = "64")))]
compile_error!("requires 64-bit Linux");

use std::ffi::{c_int, c_long};
use std::hint::{black_box, spin_loop};
use std::io::{BufRead, BufReader};
use std::sync::mpsc::{Receiver, TryRecvError, sync_channel};
use std::time::Instant;

type Edge = (usize, usize);

struct Trace {
    edges: Vec<Edge>,
    offsets: Vec<usize>,
}

fn read(path: &str) -> Trace {
    let input = std::fs::File::open(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut edges = Vec::new();
    let mut offsets = vec![0];
    for (i, line) in BufReader::new(input).lines().enumerate() {
        let line = line.unwrap();
        let mut parts = line.split_ascii_whitespace();
        let Some(left) = parts.next() else {
            offsets.push(edges.len());
            continue;
        };
        let pair = (left.parse(), parts.next().and_then(|s| s.parse().ok()));
        let (Ok(a), Some(b)) = pair else {
            panic!("{path}:{}: expected two unsigned IDs", i + 1);
        };
        assert!(parts.next().is_none(), "{path}:{}: extra field", i + 1);
        edges.push((a, b));
    }
    if offsets.last() != Some(&edges.len()) {
        offsets.push(edges.len());
    }
    assert!(offsets.len() > 1, "{path}: no components");
    Trace { edges, offsets }
}

pub(crate) fn pin(cpu: usize) {
    let thread = std::fs::read_link("/proc/thread-self").unwrap();
    let output = std::process::Command::new("taskset")
        .arg("-pc")
        .arg(cpu.to_string())
        .arg(thread.file_name().unwrap())
        .output()
        .expect("taskset is required");
    assert!(
        output.status.success(),
        "pin to CPU {cpu}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn cpu_ns() -> i128 {
    #[repr(C)]
    struct Timespec {
        sec: c_long,
        nsec: c_long,
    }
    unsafe extern "C" {
        fn clock_gettime(clock: c_int, out: *mut Timespec) -> c_int;
    }
    const CLOCK_PROCESS_CPUTIME_ID: c_int = 2;
    let mut t = Timespec { sec: 0, nsec: 0 };
    // SAFETY: on 64-bit Linux a timespec consists of two longs.
    let rc = unsafe { clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &mut t) };
    assert_eq!(rc, 0, "{}", std::io::Error::last_os_error());
    i128::from(t.sec) * 1_000_000_000 + i128::from(t.nsec)
}

#[inline(never)]
fn checksum(mut value: u64, edges: &[Edge]) -> u64 {
    for &(from, to) in edges {
        value = value.rotate_left(9).wrapping_add(from as u64) ^ (to as u64).rotate_left(32);
    }
    value
}

const SEED: u64 = 0x9e37_79b9_7f4a_7c15;

fn replay<'a>(
    trace: &'a Trace,
    width: usize,
    mut deliver: impl FnMut(&'a [Edge], bool) -> u64,
) -> u64 {
    let mut total = SEED;
    for w in trace.offsets.windows(2) {
        let mut edges = &trace.edges[w[0]..w[1]];
        while edges.len() > width {
            let (head, rest) = edges.split_at(width);
            deliver(head, false);
            edges = rest;
        }
        // Flag the last data message. Even an empty component has one fence.
        total = total.rotate_left(13).wrapping_add(deliver(edges, true));
    }
    total
}

pub(crate) fn measure(run: impl FnOnce() -> u64, expected: u64) -> (i128, i128) {
    let cpu = cpu_ns();
    let start = Instant::now();
    let result = black_box(run());
    let wall = start.elapsed().as_nanos() as i128;
    let cpu = cpu_ns() - cpu;
    assert_eq!(result, expected);
    (wall, cpu)
}

pub(crate) fn receive<T>(rx: &Receiver<T>, spin: bool) -> T {
    if spin {
        for _ in 0..512 {
            match rx.try_recv() {
                Ok(value) => return value,
                Err(TryRecvError::Empty) => spin_loop(),
                Err(TryRecvError::Disconnected) => panic!("disconnected during replay"),
            }
        }
    }
    rx.recv().unwrap()
}

fn run_policy(group: &str, trace: &Trace, helper: usize, spin: bool) -> u64 {
    let policy = if spin { "spin" } else { "block" };
    let components = trace.offsets.len() - 1;
    let empty = trace.offsets.windows(2).filter(|w| w[0] == w[1]).count();
    let edges = trace.edges.len();
    std::thread::scope(|scope| {
        let (tx, rx) = sync_channel::<(&[Edge], bool)>(8);
        let (ack, replies) = sync_channel::<u64>(1);
        let worker = scope.spawn(move || {
            pin(helper);
            ack.send(0).unwrap();
            // One blocking receive starts each replay. After the final
            // acknowledgement the helper never spins during a direct run.
            while let Ok(mut packet) = rx.recv() {
                let mut left = components;
                let mut sum = SEED;
                loop {
                    sum = checksum(sum, packet.0);
                    if packet.1 {
                        ack.send(sum).unwrap();
                        left -= 1;
                        if left == 0 {
                            break;
                        }
                        sum = SEED;
                    }
                    packet = receive(&rx, spin);
                }
            }
        });
        replies.recv().unwrap();
        let mut reference = None;
        for (batch, width) in [("component", usize::MAX), ("32", 32)] {
            let messages: usize = trace
                .offsets
                .windows(2)
                .map(|w| (w[1] - w[0]).div_ceil(width).max(1))
                .sum();
            let direct = || {
                let mut sum = SEED;
                replay(black_box(trace), width, |chunk, last| {
                    sum = checksum(sum, chunk);
                    if last {
                        std::mem::replace(&mut sum, SEED)
                    } else {
                        0
                    }
                })
            };
            let offload = || {
                replay(black_box(trace), width, |chunk, last| {
                    tx.send((chunk, last)).unwrap();
                    if last { receive(&replies, spin) } else { 0 }
                })
            };
            // One unreported warm-up pair per mode, including an agreement
            // check against the same trace with no intermediate chunking.
            let expected = direct();
            assert_eq!(*reference.get_or_insert(expected), expected);
            assert_eq!(offload(), expected);
            for pair in 1..=3 {
                let (first, (dw, dc), (ow, oc)) = if (pair % 2 == 1) == (batch == "component") {
                    (
                        "direct",
                        measure(direct, expected),
                        measure(offload, expected),
                    )
                } else {
                    let off = measure(offload, expected);
                    ("offload", measure(direct, expected), off)
                };
                let wall = ow - dw;
                let cpu = oc - dc;
                let per = |n: usize| wall as f64 / n as f64;
                let per_edge = if edges == 0 {
                    String::new()
                } else {
                    format!("{:.3}", per(edges))
                };
                println!(
                    "{group},{policy},{batch},{pair},{first},{components},{empty},{edges},{messages},\
                     {dw},{ow},{wall},{dc},{oc},{cpu},{:.3},{:.3},{per_edge},{expected}",
                    per(components),
                    per(messages),
                );
            }
        }
        drop(tx);
        worker.join().unwrap();
        reference.unwrap()
    })
}

fn run(group: &str, trace: &Trace, helper: usize) {
    let blocking = run_policy(group, trace, helper, false);
    let spinning = run_policy(group, trace, helper, true);
    assert_eq!(blocking, spinning);
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(
        args.len(),
        5,
        "usage: handoff MAIN_CPU HELPER_CPU COLD_FILE WARM_FILE"
    );
    let main: usize = args[1].parse().expect("CPU index");
    let helper: usize = args[2].parse().expect("CPU index");
    assert_ne!(main, helper, "use distinct logical CPUs");
    pin(main);
    println!(
        "group,policy,batch,pair,first,components,empty_components,edges,messages,\
         direct_wall_ns,offload_wall_ns,delta_wall_ns,direct_cpu_ns,offload_cpu_ns,delta_cpu_ns,\
         wall_delta_per_component_ns,wall_delta_per_message_ns,wall_delta_per_edge_ns,checksum"
    );
    run("cold", &read(&args[3]), helper);
    run("warm", &read(&args[4]), helper);
}
