//! Execute an already checked input with fresh registers and console output.
//! Print the digest only after stopping the clock.
#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;
#[allow(dead_code)]
#[path = "../../../crates/yu-core/examples/math_pdf/cli.rs"]
mod pdf;

use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{self, BufRead},
    path::PathBuf,
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::script::{Host, PrintInputs, PrintJob, RunInput, RunTarget};

fn main() {
    let path = PathBuf::from(std::env::args_os().nth(1).unwrap())
        .canonicalize()
        .unwrap();
    let text: Arc<str> = fs::read_to_string(&path).unwrap().into();
    let print = path.ends_with("article.yu");
    let dest = "article.pdf".to_string();
    let input = RunInput::standard(&text, Some(&path), print, true).unwrap();
    input
        .execute(|target| {
            let (kind, renderer) = match target {
                RunTarget::Script(_, Some(ref strings)) if print => (
                    "writer",
                    Some(pdf::Renderer::load(strings.clone(), &text).unwrap()),
                ),
                RunTarget::Script(_, None) if !print => ("script", None),
                RunTarget::Registers(_) if !print => ("registers", None),
                _ => panic!("unexpected target"),
            };
            println!("ready {kind}");
            for line in io::stdin().lock().lines() {
                let count = line.unwrap().parse::<usize>().unwrap();
                let mut digest = Sha256::new();
                let mut elapsed = 0;
                for _ in 0..count {
                    let mut out = Vec::new();
                    let mut documents = Vec::new();
                    let start = Instant::now();
                    let roots = match target {
                        RunTarget::Registers(p) => {
                            p.run_with_args(&mut out, 65_536, Host::Native, &[])?;
                            Vec::new()
                        }
                        RunTarget::Script(s, None) => {
                            s.run_with_args(&mut out, 65_536, Host::Native, &[])?
                        }
                        RunTarget::Script(s, Some(_)) => {
                            let r = renderer.as_ref().unwrap();
                            let job = PrintJob {
                                destination: &dest,
                                options: Ok(&r.options),
                                documents: &mut documents,
                            };
                            s.run_with_print_inputs(
                                &mut out,
                                65_536,
                                &[],
                                |_| panic!("unexpected resource"),
                                PrintInputs::Documents(job, &r.metrics),
                            )?
                            .0
                        }
                    };
                    elapsed += start.elapsed().as_nanos();
                    assert_eq!(documents.is_empty(), !print);
                    let bytes = serde_json::to_vec(&(out, roots, documents)).unwrap();
                    digest.update(bytes.len().to_le_bytes());
                    digest.update(bytes);
                }
                println!("{elapsed} {:x}", digest.finalize());
            }
            Ok(Vec::new())
        })
        .unwrap();
}
