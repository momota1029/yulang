//! A rectangular traversal is one computation in row order. Slicing
//! and resuming keep the same logically immutable list of rows.
use super::*;
use yu_core::effect::nominal::syntax::script::RunError;

#[test]
fn each_grid_rebinds_columns_coefficients_and_callback_id() {
    let src = r#"my run n f =
    my grid = (0..<43).map: \i -> (0..<n).map: \j -> f i j
    say (grid[0][n-1],grid[35][0],grid[42][n-1])
    say: (0..<43).fold 0: \s i -> (0..<n).fold s: \a j ->
        my x = f i j
        if a<x: x else: a
my offset k = \i j -> k*i+(j+1)*(j+1)
my another i j = i-j
run 3 (offset 7)
run 9 another
run 128 (offset 2)
run 129 another"#;
    let t = check(
        src,
        "(9, 246, 303)\n303\n(-8, 35, 34)\n42\n(16384, 71, 16468)\n16468\n(-128, 35, -86)\n42\n",
    );
    assert_eq!(t.grouped_steps, 2 * 43 * (3 + 9 + 128 + 129));
}

#[test]
fn an_effectful_callback_cannot_inherit_a_numeric_template() {
    let src = r#"my run f =
    my grid = (0..<41).map: \i -> (0..<4).map: \j -> f i j
    say grid[40]
my silent i j = i+j
my loud i j =
    if i==7 and j==2: say 777
    i-j
run silent
run loud
run silent"#;
    let t = check(
        src,
        "[40, 41, 42, 43]\n777\n[40, 39, 38, 37]\n[40, 41, 42, 43]\n",
    );
    assert_eq!(t.grouped_steps, 2 * 41 * 4);
}

#[test]
fn packed_blocks_feed_qr_without_changing_the_input() {
    let src = r#"my rows = (0..<41).map: \i -> (0..<5).map: \j ->
    if i*j<49: 1.0*(i-j) else: (1.0+j)/(i+1.0)
my r = [[0.0,0.0,0.0,0.0,0.0],[0.0,0.0,0.0,0.0,0.0]]
say: qr_update r rows
say rows[32]
say r"#;
    let t = diff(&Prelude::standard().unwrap(), src, None, None);
    assert!(t.grouped_steps >= 205);
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn delayed_matrix_and_its_transpose_use_both_scans() {
    // Keep the ordinary Linux test stack here even when someone runs
    // the full suite with a larger RUST_MIN_STACK. This path includes
    // first-use compilation of the delayed matrix and its callbacks.
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(check_delayed_matrix_scans)
        .unwrap()
        .join()
        .unwrap();
}

#[cfg(not(target_family = "wasm"))]
fn check_delayed_matrix_scans() {
    use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};
    let src = r#"use std::bioc::singular::*
use std::bioc::delayed::*
my a = delayed 144 4: \i j ->
    if not (i < j*36) and (i < (j+1)*36): 1.0*(j+1)
    else: 0.0
say: singular_values(block_size=48,a)
say: singular_values(block_size=72,a.delayed_transpose)"#;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("svd.yu");
    fs::write(&path, src).unwrap();
    RunInput::standard(&src.into(), Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(program) = target else {
                panic!("expected register execution");
            };
            let (out, t) = program.observe(65536).unwrap();
            // Each QR reduction also initializes one four-element
            // zero row, shared by all rows of its triangular factor.
            assert_eq!(t.certified_steps, 2 * 4);
            assert_eq!(t.grouped_steps, 2 * 2 * 144 * 4 + t.certified_steps);
            let text = String::from_utf8(out).unwrap();
            let lines = text.lines().collect::<Vec<_>>();
            assert_eq!(lines.len(), 2);
            assert_eq!(lines[0], lines[1]);
            let xs = lines[0]
                .trim_matches(['[', ']'])
                .split(", ")
                .collect::<Vec<_>>();
            assert_eq!(xs.len(), 4);
            for (x, expected) in xs.iter().zip([24., 18., 12., 6.]) {
                assert!((x.parse::<f64>().unwrap() - expected).abs() < 1e-10);
            }
            Ok(Vec::new())
        })
        .unwrap();
}

#[test]
fn flattening_is_in_row_order_and_keeps_repeated_indices() {
    let mut expected = String::new();
    for k in [3, 7] {
        let mut seed = 5;
        let mut rows = vec![];
        for i in -23..44 {
            let mut row = vec![];
            for j in [3, 0, 3, 7, 1] {
                let value = i * k - j;
                row.push(value);
                seed = value - seed;
            }
            rows.push(row);
        }
        expected.push_str(&format!("{rows:?}\n{seed}\n"));
    }
    let t = check(
        r#"my run k =
    my cols = [3,0,3,7,1]
    my rows = ((-23)..<44).map: \i -> cols.map: \j -> i*k-j
    say rows
    say: ((-23)..<44).fold 5: \s i -> cols.fold s: \a j -> (i*k-j)-a
run 3
run 7"#,
        &expected,
    );
    assert!(t.grouped_steps >= 4 * 335);
}

#[test]
fn packed_numbers_survive_row_selection_concatenation_and_two_resumptions() {
    let t = check(
        r#"act bit:
    our coin: () -> bool
my both(action: [bit] _) = catch action:
    bit::coin(), k -> both(k true) + both(k false)
my xs = (0..<65).map: \i -> (0..<4).map: \j -> 1.0*(i+j)
my saved = xs[63]
say: both:
    my r = if bit::coin(): xs[10] else: xs[11]
    r + saved
say saved
say xs[0]"#,
        "[10.0, 11.0, 12.0, 13.0, 63.0, 64.0, 65.0, 66.0, 11.0, 12.0, 13.0, 14.0, 63.0, 64.0, 65.0, 66.0]\n[63.0, 64.0, 65.0, 66.0]\n[0.0, 1.0, 2.0, 3.0]\n",
    );
    assert!(t.grouped_steps >= 260);
    assert_eq!(t.resumes, 2);
}

#[test]
fn a_ragged_source_and_empty_axes_keep_their_lengths() {
    let t = check(
        r#"my empty n = (0..<n).map: \i -> (0..<0).map: \j -> i+j
my jagged n = (0..<n).map: \i -> (0..<i).map: \j -> i-j
my xs = jagged 20
say (builtin::length (empty 99), xs[0], xs[3], xs[19][18])"#,
        "(99, [], [3, 2, 1], 1)\n",
    );
    assert_eq!(t.grouped_steps, 0);
}

#[test]
fn row_overflow_retries_with_arbitrary_precision() {
    let t = check(
        r#"my xs = (0..<81).map: \i -> (0..<4).map: \j ->
    if i==69 and j==3: i+9223372036854775807
    else: i+j
say (xs[68],xs[69],xs[70])"#,
        "([68, 69, 70, 71], [69, 70, 71, 9223372036854775876], [70, 71, 72, 73])\n",
    );
    assert_eq!(t.grouped_steps, 0);
}

#[test]
fn the_first_aborting_cell_is_the_same_after_retry() {
    let src = r#"my run f = (0..<120).fold 0: \s i ->
    (0..<5).fold s: \a j -> a + f i j
my read i j =
    if i==53 and j==4: builtin::abort "first row"
    if i==54 and j==0: builtin::abort "first column"
    i+j
say 11
say: run read"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let (mut first, mut next) = (Vec::new(), Vec::new());
    for result in [
        script
            .run_with_host(&mut first, 32, Host::Preview)
            .map(drop),
        p.run_to(&mut next, 32),
    ] {
        assert!(matches!(result, Err(RunError::Abort(m)) if m.as_ref()=="first row"));
    }
    assert_eq!(first, b"11\n");
    assert_eq!(first, next);
}

#[test]
fn dense_products_use_only_the_visible_rows_and_row_elements() {
    let src = r#"my middle xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my rows = (0..<41).map: \i -> (0..<5).map: \j -> 1.0*(i+j)
my a = mat (middle rows)
my x = vec (rows[0])
say: a * x
say: vec (middle (rows[12]))
say rows[40]"#;
    let products = (1..40)
        .map(|i| format!("{}.0", 10 * i + 30))
        .collect::<Vec<_>>()
        .join(", ");
    let stats = check(
        src,
        &format!("vec [{products}]\nvec [13.0, 14.0, 15.0]\n[40.0, 41.0, 42.0, 43.0, 44.0]\n"),
    );
    assert!(stats.grouped_steps >= 41 * 5);
}

#[test]
fn replacing_a_packed_row_preserves_earlier_matrix_products() {
    let src = r#"my $rows = (0..<20).map: \i -> (0..<8).map: \j -> (i+j)*1.0
my a = mat $rows
my u = vec [1.0,0,0,0,0,0,0,0]
my v = vec: (0..<20).map: \i -> 1.0
&rows[0] = [40.0,1,2,3,4,5,6,7]
my b = mat $rows
say: dot (a*u) v
say: dot (b*u) v
say: dot ((b-a)*u) v"#;
    let stats = check(src, "190.0\n230.0\n40.0\n");
    assert!(stats.grouped_steps >= 20 * 8);
}

#[test]
fn dense_and_qr_inputs_keep_repeated_row_views_and_mixed_number_rounding() {
    let src = r#"my middle xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my x = (0..<20).map: \i -> (0..<8).map: \j -> (i*10+j)*1.0
my reassembled = [middle x[14],middle x[2],middle x[14]]
say: mat reassembled
say: mat [[-0.0,0,0,1],[2,1/2,9007199254740993,1/3]]
say: mat [[1,0],[0,1]]
say: qr_update [[0.0,0,0,0,0,0]] reassembled"#;
    let stats = diff(&Prelude::standard().unwrap(), src, None, None);
    assert!(stats.grouped_steps >= 20 * 8);
}

#[test]
fn a_dense_vector_keeps_both_slice_ends_and_the_source() {
    let src = r#"my xs = (0..<1026).map: \i -> 1.0*i
my inside = case xs:
    [_, ..ys, _] -> ys
    _ -> []
my v = vec inside
say: dot v v
say: (xs[0],xs[1025])"#;
    let sum: i64 = (1_i64..=1024).map(|i| i * i).sum();
    let stats = check(src, &format!("{sum}.0\n(0.0, 1025.0)\n"));
    assert!(stats.grouped_steps > 0);
}

#[test]
fn dense_vectors_keep_the_original_packed_values_after_a_write() {
    let src = r#"my $xs = (0..<520).map: \i ->
    if i == 0: 1e20
    else if i == 1: 1.0
    else if i == 2: -1e20
    else: 0.0
my v = vec $xs
my ones = vec: (0..<520).map: \_ -> 1.0
&xs[3] = 11.0
say: dot v ones
say: dot ones (vec $xs)
say: dot (v+ones) ones
say: (mat [$xs]) * ones"#;
    let stats = check(src, "0.0\n11.0\n517.0\nvec [11.0]\n");
    assert!(stats.grouped_steps > 0);
}

#[test]
fn a_float_leading_vector_keeps_signed_zero_and_rounds_mixed_values_once() {
    check(
        r#"say: vec [-0.0,2,1/2,9007199254740993]"#,
        "vec [-0.0, 2.0, 0.5, 9007199254740992.0]\n",
    );
}

#[test]
fn a_qr_update_borrows_the_same_bounded_rectangle_as_a_dense_product() {
    // Cross the 128-cell threshold for a packed rectangular traversal.
    let src = r#"my rows = (0..<83).map: \i -> (0..<2).map: \j -> 1.0*(i+j)
my inside = case rows:
    [_, ..ys, _] -> ys
    _ -> []
say: qr_update [[0.0,0.0]] inside
say rows[82]"#;
    let stats = diff(&Prelude::standard().unwrap(), src, None, None);
    assert!(stats.grouped_steps >= 83 * 2);
}

#[test]
fn checked_row_products_borrow_only_the_visible_binary64_operands() {
    let src = r#"my finite(x: float) = x-x == 0.0
my checked(x: vec float, y: vec float) =
    my s = dot x y
    if not finite s: builtin::abort "overflow"
    s
my middle xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my run(rows: list (list float), x: list float) =
    my u = vec x
    my a = rows.map: \b -> checked u: vec b
    my b = rows.map: \v -> dot (vec v) u
    say (a[0], b[builtin::length b - 1])
my rows = (0..<41).map: \i -> (0..<5).map: \j -> 1.0*(i+j)
run (middle rows) [1.0,1.0,1.0,1.0,1.0]
run [[1e20,1.0,-1e20],[1e20,-1e20,1.0]] [1.0,1.0,1.0]
say rows[0]"#;
    let stats = check(
        src,
        "(15.0, 205.0)\n(0.0, 1.0)\n[0.0, 1.0, 2.0, 3.0, 4.0]\n",
    );
    assert!(stats.grouped_steps >= 41 * 5 + 2 * (39 + 2), "{stats:?}");
}

#[test]
fn row_products_replay_the_first_error_and_keep_effectful_callbacks() {
    let src = r#"my run(rows: list (list float), x: list float) =
    my u = vec x
    rows.map: \b ->
        my s = dot u: vec b
        if not (s-s == 0.0): builtin::abort "first overflow"
        s
say 11
say: run [[0.0,1.0],[1e308,1.0],[3.0]] [1e308,1.0]"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let (mut first, mut next) = (Vec::new(), Vec::new());
    for result in [
        script
            .run_with_host(&mut first, 32, Host::Preview)
            .map(drop),
        p.run_to(&mut next, 32),
    ] {
        assert!(matches!(result, Err(RunError::Abort(m)) if m.as_ref()=="first overflow"));
    }
    assert_eq!(first, b"11\n");
    assert_eq!(first, next);

    check(
        r#"my run(rows: list (list float)) =
    my v = vec [1.0]
    rows.map: \b ->
        my s = dot v: vec b
        if s > 2.0: say s
        s
say: run [[1.0],[3.0]]"#,
        "3.0\n[1.0, 3.0]\n",
    );
}

#[test]
fn nested_row_products_preserve_slices_and_the_order_of_rectangular_results() {
    let src = r#"my checked(x: vec float, y: vec float) =
    my s = dot x y
    if not (s-s == 0.0): builtin::abort "overflow"
    s
my middle xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my run(x: list (list float), y: list (list float)) =
    x.map: \a ->
        my u = vec a
        y.map: \b -> checked u: vec b
my x = (0..<18).map: \i -> (0..<9).map: \j -> 1.0*(i+j)
my y = (0..<21).map: \i -> (0..<9).map: \j -> 1.0*(2*i-j)
say: run (middle x) (middle y)
say x[0]"#;
    let mut expected = Vec::new();
    for i in 1..17 {
        let row = (1..20)
            .map(|j| {
                let sum: i32 = (0..9).map(|k| (i + k) * (2 * j - k)).sum();
                format!("{sum}.0")
            })
            .collect::<Vec<_>>();
        expected.push(format!("[{}]", row.join(", ")));
    }
    let stats = check(
        src,
        &format!(
            "[{}]\n[0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]\n",
            expected.join(", ")
        ),
    );
    assert_eq!(
        stats.grouped_steps,
        18 * 9 + 21 * 9 + 16 * (19 + 1),
        "{stats:?}"
    );
}

#[test]
fn a_nonfinite_tile_keeps_the_first_failing_dot_and_prior_output() {
    let src = r#"my run(x: list (list float), y: list (list float)) =
    x.map: \a ->
        my u = vec a
        y.map: \b ->
            my s = dot u: vec b
            if not (s-s == 0.0):
                if s > 0.0: builtin::abort "second"
                builtin::abort "first"
            s
my x = (0..<20).map: \i -> (0..<8).map: \j ->
    if j==1 and i>9: 1e200 else: i*1.0
my y = (0..<18).map: \i -> (0..<8).map: \j ->
    if j==1 and i==4: -1e200
    else if j==1 and i>4: 1e200
    else: i*1.0
say 5
say: run x y"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let (mut first, mut next) = (Vec::new(), Vec::new());
    for result in [
        script
            .run_with_host(&mut first, 65536, Host::Preview)
            .map(drop),
        p.run_to(&mut next, 65536),
    ] {
        assert!(matches!(result, Err(RunError::Abort(m)) if m.as_ref()=="first"));
    }
    assert_eq!(first, b"5\n");
    assert_eq!(first, next);
}

#[test]
fn symmetric_row_products_keep_the_first_error_in_row_order() {
    // The first failing cell is above the diagonal. A later diagonal
    // square also overflows, but has the opposite sign.
    let src = r#"my run(x: list (list float)) =
    x.map: \a ->
        my u = vec a
        x.map: \b ->
            my s = dot u: vec b
            if not (s-s == 0.0):
                if s > 0.0: builtin::abort "diagonal"
                builtin::abort "off diagonal"
            s
my x = (0..<19).map: \i -> (0..<17).map: \j ->
    if i==13: -1e200 else: 1e120
say 7
say: run x"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    assert!(matches!(
        program.run_to(&mut out, 65536),
        Err(RunError::Abort(m)) if m.as_ref() == "off diagonal"
    ));
    assert_eq!(out, b"7\n");
}
