#[path = "tree/crates/yu-core/native/allocator.rs"]
mod allocator;
#[path = "tree/crates/yu-core/examples/math_pdf/cli.rs"]
mod pdf;
use std::{env, fs, path::Path, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, PrintJob},
};
fn main() {
    let t = Instant::now();
    let lib = Prelude::standard().unwrap();
    println!("prelude 0 {} 0 0", t.elapsed().as_nanos());
    let dest = env::var("OUT").unwrap() + "/article.pdf";
    for (i, file) in env::args().skip(1).enumerate() {
        let path = Path::new(&file);
        let source: Arc<str> = fs::read_to_string(path).unwrap().into();
        let mut out = Vec::new();
        let mut stats = None;
        let start = Instant::now();
        let roots = lib
            .run_entry(source.clone(), Some(path), true, |s, literals| {
                let build = start.elapsed().as_nanos();
                let now = Instant::now();
                let roots = if let Some(strings) = literals {
                    let renderer = pdf::Renderer::load(strings).unwrap();
                    let mut documents = Vec::new();
                    let (roots, boxes) = s.run_with_print_job(
                        &mut out,
                        65536,
                        &[],
                        |name| {
                            fs::read_to_string(path.with_file_name(name))
                                .map(Into::into)
                                .map_err(|e| e.to_string())
                        },
                        PrintJob {
                            destination: &dest,
                            options: Ok(&renderer.options),
                            documents: &mut documents,
                        },
                    )?;
                    pdf::publish(
                        Ok(renderer),
                        path,
                        &source,
                        s.render_sources(),
                        boxes,
                        documents,
                        Some(&dest),
                    )
                    .unwrap();
                    roots
                } else {
                    s.run_with_args(&mut out, 65536, Host::Native, &[])?
                };
                stats = Some((build, now.elapsed().as_nanos(), s.control_words()));
                Ok(roots)
            })
            .unwrap();
        let total = start.elapsed().as_nanos();
        let (compile, run, words) = stats.unwrap();
        println!("{file} {} {compile} {run} {words} {total}", source.len());
        eprintln!("{file} {i} {roots:?} {:?}", String::from_utf8(out).unwrap());
    }
}
