//! Count deserialization separately, then check exact serialization and full linking.
use std::{env, fs};
use yu_core::recursive::branch::Image;

include!(env!("ALLOCATOR_RS"));

fn main() {
    let mut args = env::args_os().skip(1);
    let version = args.next().unwrap().into_string().unwrap();
    for task in ["paths", "graphics"] {
        let bytes = fs::read(args.next().unwrap()).unwrap();
        let initial = LIVE.load(Relaxed);
        PEAK.store(initial, Relaxed);
        for n in [&ALLOCS, &REALLOCS, &BYTES] {
            n.store(0, Relaxed);
        }
        let image: Image = serde_json::from_slice(&bytes).unwrap();
        let allocs = ALLOCS.load(Relaxed);
        let reallocs = REALLOCS.load(Relaxed);
        let requested = BYTES.load(Relaxed);
        let peak = PEAK.load(Relaxed) - initial;
        let retained = LIVE.load(Relaxed) - initial;
        assert!(serde_json::to_vec(&image).unwrap() == bytes);
        image.link().unwrap();
        println!(
            "{task},{version},{},{allocs},{reallocs},{requested},{peak},{retained}",
            bytes.len()
        );
    }
}
