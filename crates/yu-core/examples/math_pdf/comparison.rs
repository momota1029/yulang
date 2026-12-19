//! Compare the public commands' boxes, before page placement or PDF rounding.
//! The optional test reads a LuaLaTeX log. It never invokes TeX on a manuscript.
use super::*;

#[test]
#[ignore = "requires STIX_MATH and AMS_LOG from notes/verification/yumark-amsmath.md"]
fn compare_amsmath_boxes() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(compare)
        .unwrap()
        .join()
        .unwrap();
}

fn compare() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../notes/verification/yumark-amsmath-fractions.yu");
    let text = fs::read_to_string(&source).unwrap();
    let font = fs::read(env::var_os("STIX_MATH").unwrap()).unwrap();
    let symbols = "1234+()𝑛𝑘𝑥𝑦";
    let table = measure::table(&font, symbols, true).unwrap();
    let mut args = vec!["--flow".to_string(), symbols.to_string()];
    args.extend(table.values().map(|n| n.to_string()));
    let mut script = None;
    let result = layout(
        &source,
        &text,
        &mut args,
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
    let actual = result
        .commands
        .lines()
        .filter_map(|line| {
            let [kind, _, w, h, d] = line.split_ascii_whitespace().collect::<Vec<_>>()[..] else {
                return None;
            };
            matches!(kind, "display" | "inline")
                .then(|| [w, h, d].map(|n| n.parse::<f64>().unwrap() / 100.))
        })
        .collect::<Vec<_>>();
    let log = fs::read_to_string(env::var_os("AMS_LOG").unwrap()).unwrap();
    let expected = log
        .lines()
        .filter_map(|line| line.strip_prefix("YU "))
        .collect::<Vec<_>>();
    assert_eq!(actual.len(), 14);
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
    assert!(worst <= 0.02, "largest difference {worst}pt");
}
