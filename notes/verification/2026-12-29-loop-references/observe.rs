use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    for path in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&path).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let (out, s) = p.observe(65536).unwrap();
        println!(
            "{} {:?} batch={} checked={} local={} certified={} reduced={} grouped={} mapped={} copied={}",
            path.split('/').next_back().unwrap(),
            String::from_utf8_lossy(&out),
            s.batch_elements,
            s.checked_steps,
            s.local_steps,
            s.certified_steps,
            s.reduced,
            s.grouped_steps,
            s.mapped,
            s.copied_items
        );
    }
}
