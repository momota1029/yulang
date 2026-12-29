#![cfg(feature = "syntax")]
//! A paper explores the reads of each fragment, including hidden reads in
//! other functions. An ordinary rendering resumes just the initial branch.
use serde_json::{Value, json};
use yu_core::effect::nominal::syntax::{Prelude, script::RunError};

fn run(source: &str, publish: bool) -> Result<String, RunError> {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let mut out = Vec::new();
    let args = ["--html".to_string()];
    let mut profile = args.to_vec();
    if publish {
        profile.push("--paper".into());
    }
    script.run_with_print_options(&mut out, 65536, &args, |_| unreachable!(), &profile)?;
    Ok(String::from_utf8(out).unwrap())
}

fn read(line: &str) -> Value {
    let json = line
        .strip_prefix("<yu-choices>")
        .unwrap()
        .strip_suffix("</yu-choices>")
        .unwrap();
    assert!(!json.contains(['<', '\t']));
    serde_json::from_str(json).unwrap()
}

#[test]
fn repeats_share_the_answer_and_branches_ask_only_for_the_inputs_they_use() {
    let source = r#"use std::mark::inputs::*
use std::mark::typeset::*
my d = slider "d" "次元" 2 4 3
my k = up_to "k" "項数" 1 d 9
my numeral(n:int) = math {mathml:"<mn>%{n}</mn>",}
my get_terms() = value k
my both = formula:
    my r = get_terms()
    my n = value d
    if r > n or not (r == get_terms()): builtin::abort "impossible state"
    numeral(10*n+r)
my conditional = formula:
    my r = get_terms()
    if r == 1: numeral(value d) else: numeral r
say both.mathml
say conditional.mathml"#;
    assert_eq!(run(source, false).unwrap(), "<mn>33</mn>\n<mn>3</mn>\n");
    let out = run(source, true).unwrap();
    let lines = out.lines().map(read).collect::<Vec<_>>();
    let d = json!(["d", "次元", 2, 4, 3]);
    let k = json!(["k", "項数", 1, 4, 3]);
    assert_eq!(
        lines[0],
        json!([
            [d, k],
            1,
            [
                [[d], 2, ["<mn>21</mn>", "<mn>31</mn>", "<mn>41</mn>"]],
                [[d], 2, ["<mn>22</mn>", "<mn>32</mn>", "<mn>42</mn>"]],
                [[d], 3, ["<mn>33</mn>", "<mn>43</mn>"]],
                [[d], 4, ["<mn>44</mn>"]]
            ]
        ])
    );
    assert_eq!(
        lines[1],
        json!([
            [d, k],
            1,
            [
                [[d], 2, ["<mn>2</mn>", "<mn>3</mn>", "<mn>4</mn>"]],
                "<mn>2</mn>",
                "<mn>3</mn>",
                "<mn>4</mn>"
            ]
        ])
    );
}

#[test]
fn the_initial_render_does_not_evaluate_other_settings() {
    let source = r#"use std::mark::inputs::*
use std::mark::typeset::*
my axis = slider "x" "幅" -1 1 -5
my one = formula:
    my x = value axis
    if x == 1: builtin::abort "last setting"
    math {mathml:"<mn>%{x}</mn>",}
say one.mathml"#;
    assert_eq!(run(source, false).unwrap(), "<mn>-1</mn>\n");
    assert!(matches!(run(source,true), Err(RunError::Abort(s)) if s.as_ref() == "last setting"));
}

#[test]
fn native_metrics_preserve_program_arguments_handlers_and_destination() {
    use yu_core::effect::nominal::syntax::script::{PrintInputs, PrintJob};

    let script = Prelude::standard()
        .unwrap()
        .compile_script(
            r#"use std::mark::typeset::*
my run (x: [args] _) = catch x: args::get(), k -> k ["mock"]
say (run (std::io::args::get()))
say (args::get())
say (output_path())"#
                .into(),
        )
        .unwrap();

    let destination = "紙.pdf".to_owned();
    let program = ["external".to_owned(), "001".to_owned()];
    let header = ["--flow".to_owned(), String::new()];
    let mut metrics = vec![0; 4097];
    metrics[18] = 34;
    metrics[19] = metrics.len() as i32;
    metrics[20] = i32::MIN;
    metrics[21] = i32::MAX;
    let mut options = header.to_vec();
    options.extend(metrics.iter().map(i32::to_string));

    let mut out = Vec::new();
    let mut documents = Vec::new();
    script
        .run_with_print_inputs(
            &mut out,
            65_536,
            &program,
            |_| unreachable!(),
            PrintInputs::Documents(
                PrintJob {
                    destination: &destination,
                    options: Ok(&header),
                    documents: &mut documents,
                },
                &metrics,
            ),
        )
        .unwrap();
    assert_eq!(out, "[mock]\n[external, 001]\n紙.pdf\n".as_bytes());
    assert!(documents.is_empty());

    let mut expected = Vec::new();
    script
        .run_with_print_options(
            &mut expected,
            65_536,
            &options,
            |_| unreachable!(),
            &options,
        )
        .unwrap();
    out.clear();
    script
        .run_with_print_inputs(
            &mut out,
            65_536,
            &header,
            |_| unreachable!(),
            PrintInputs::Stream(&header, &metrics),
        )
        .unwrap();
    assert_eq!(out, expected);
    assert!(out.starts_with(b"[mock]\n[--flow, , "));

    let mut preview = Vec::new();
    script
        .run_preview_with_metrics(
            &mut preview,
            65_536,
            &header,
            &metrics,
            |_| unreachable!(),
            |_, _, _| unreachable!(),
        )
        .unwrap();
    assert_eq!(preview, expected);

    out.clear();
    script
        .run_with_print_job(
            &mut out,
            65_536,
            &program,
            |_| unreachable!(),
            PrintJob {
                destination: &destination,
                options: Ok(&options),
                documents: &mut documents,
            },
        )
        .unwrap();
    assert_eq!(out, "[mock]\n[external, 001]\n紙.pdf\n".as_bytes());
}
