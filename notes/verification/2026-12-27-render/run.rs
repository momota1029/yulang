use std::{
    env, fs,
    io::{self, BufRead},
    time::Instant,
};
use yu_core::effect::nominal::syntax::Prelude;
#[cfg(reuse)]
use yu_core::typeset::pdf::FormulaShaper;
#[cfg(not(reuse))]
use yu_core::typeset::pdf::FormulaText;

// Keep both programs alive. Only execution and label measurement are timed.
fn main() {
    let args: Vec<_> = env::args().collect();
    let src = fs::read_to_string(&args[1]).unwrap();
    let bytes = fs::read(&args[2]).unwrap();
    let program = Prelude::standard()
        .unwrap()
        .compile_at(src.into(), None, false)
        .unwrap();
    let labels: Vec<_> = (0..512)
        .map(|i| format!("半径 {i} / 角度 {i} 度"))
        .collect();
    for line in io::stdin().lock().lines() {
        let id = line.unwrap();
        let start = Instant::now();
        let mut commands = Vec::new();
        program.run(&mut commands, 512).unwrap();
        let draw = start.elapsed().as_nanos();
        let start = Instant::now();
        let runs = {
            #[cfg(reuse)]
            let mut shaper = FormulaShaper::new(&bytes).unwrap();
            labels
                .iter()
                .map(|s| {
                    #[cfg(reuse)]
                    let item = shaper.measure(s).unwrap();
                    #[cfg(not(reuse))]
                    let item = FormulaText::measure(&bytes, s).unwrap();
                    item
                })
                .collect::<Vec<_>>()
        };
        let shape = start.elapsed().as_nanos();
        let mut answer = String::new();
        for run in runs {
            use std::fmt::Write;
            writeln!(answer, "{} {} {}", run.width, run.up, run.down).unwrap();
            for g in run.glyphs {
                writeln!(
                    answer,
                    "{} {:?} {} {} {}",
                    g.glyph_id.to_u32(),
                    g.text_range,
                    g.x_advance,
                    g.x_offset,
                    g.y_offset
                )
                .unwrap();
            }
        }
        assert!(!commands.is_empty());
        fs::write(&args[3], &commands).unwrap();
        fs::write(&args[4], answer).unwrap();
        println!("{id} {draw} {shape}");
    }
}
