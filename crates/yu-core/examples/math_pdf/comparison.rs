//! Compare the public commands' boxes, before page placement or PDF rounding.
//! The optional test reads a LuaLaTeX log. It never invokes TeX on a manuscript.
use super::*;

#[test]
#[ignore = "requires STIX_MATH and AMS_LOG from notes/verification/yumark-amsmath.md"]
fn compare_amsmath_boxes() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let worst = compare(
                "amsmath-fractions",
                "STIX_MATH",
                Path::new(&env::var_os("AMS_LOG").unwrap()),
                14,
            );
            assert!(worst <= 0.02, "largest difference {worst}pt");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "requires STIX_MATH, LM_MATH and FENCE_LOGS from notes/verification/yumark-amsmath.md"]
fn compare_left_right_boxes() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let logs = std::path::PathBuf::from(env::var_os("FENCE_LOGS").unwrap());
            let mut worst = 0f64;
            for (font, file) in [("LM_MATH", "lm.log"), ("STIX_MATH", "stix.log")] {
                println!("{font}");
                worst = worst.max(compare("fences", font, &logs.join(file), 18));
            }
            assert!(worst <= 0.02, "largest difference {worst}pt");
        })
        .unwrap()
        .join()
        .unwrap();
}

fn compare(fixture: &str, font_var: &str, log: &Path, count: usize) -> f64 {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../notes/verification/yumark-{fixture}.yu"));
    let text = fs::read_to_string(&source).unwrap();
    let font = fs::read(env::var_os(font_var).unwrap()).unwrap();
    let symbols = "1234+()𝑛𝑘𝑥𝑦[]|";
    let table = measure::table(&font, symbols, true).unwrap();
    let mut args = vec!["--flow".to_string(), symbols.to_string()];
    args.extend(table.values().map(|n| n.to_string()));
    let mut script = None;
    let result = layout(
        &source,
        &text,
        &mut args,
        &[],
        &[],
        false,
        &mut Timing::default(),
        None,
        &mut script,
    )
    .unwrap();
    assert_eq!(
        result
            .commands
            .lines()
            .filter(|line| line.starts_with("inline "))
            .count(),
        3
    );
    let mut pt = 0.;
    let actual = result
        .commands
        .lines()
        .filter_map(|line| {
            let fields = line.split_ascii_whitespace().collect::<Vec<_>>();
            if let ["style", _, size] = fields[..] {
                pt = size.parse::<f64>().unwrap();
            }
            let [kind, _, w, h, d] = fields[..] else {
                return None;
            };
            matches!(kind, "display" | "inline")
                .then(|| [w, h, d].map(|n| n.parse::<f64>().unwrap() * pt / 1000.))
        })
        .collect::<Vec<_>>();
    let log = fs::read_to_string(log).unwrap();
    let expected = log
        .lines()
        .filter_map(|line| line.strip_prefix("YU "))
        .collect::<Vec<_>>();
    assert_eq!(actual.len(), count);
    assert_eq!(actual.len(), expected.len());
    let mut worst = 0f64;
    for (line, got) in expected.into_iter().zip(actual) {
        let (name, values) = line.split_once(' ').unwrap();
        let want = values
            .split(',')
            .map(|s| s.strip_suffix("pt").unwrap().parse::<f64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(want.len(), 3);
        let error = got
            .iter()
            .zip(&want)
            .map(|(a, b)| (a - b).abs())
            .fold(0f64, f64::max);
        println!("{name}: {got:?} vs {want:?}  max {error:.5} pt");
        worst = worst.max(error);
    }
    worst
}
