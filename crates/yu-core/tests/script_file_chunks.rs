#![cfg(feature = "syntax")]
//! §8.5. Absolute byte offsets and line continuations share the file effect.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

#[test]
fn chunk_and_fold_infer_without_a_loop_in_the_importer() {
    let lib = Prelude::standard().unwrap();
    let src = r#"our read p i n = std::io::file::read_chunk p i n
our raw p i n = std::io::file::file::read_chunk (p,i,n)
our count p = std::io::file::fold_lines p 0 (\n line -> n+1)
our fold p z f = std::io::file::fold_lines p z f"#;
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types
            .iter()
            .map(|(_, t)| t.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "std::text::path::path -> int -> int -> [file, std::io::file::io_err] (str, int)",
            "std::text::path::path -> int -> int -> [file] result (str, int) std::io::file::io_err",
            "std::text::path::path -> [file, std::io::file::io_err] int",
            "std::text::path::path -> 'a -> (('a | 'b) -> ['e] str -> ['e1] 'b) -> ['e, 'e1, file, std::io::file::io_err] 'b",
        ]
    );
    for bad in [
        // Import the file library, then demand the private operation at
        // a user site. An unused definition can defer name resolution.
        r#"our read p = std::io::file::read_text p
my empty: list str = []
my xs = builtin::str_line_block empty "x""#,
        "our bad p = std::io::file::read_chunk p true 1",
        "our bad p = std::io::file::file::read_chunk (p,0,2..<5)",
        "our bad p = std::io::file::fold_lines p 0 (\\n (line: int) -> n+line)",
    ] {
        assert!(lib.compile_script(bad.into()).is_err(), "{bad}");
    }
}

#[test]
fn a_handler_can_supply_data_and_next_offsets_without_native_io() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my p = std::text::path::of_bytes (std::text::str::to_bytes "/mock")
my mock (x: [_] _) = catch x:
    std::io::file::file::read_chunk (path,start,size), k ->
        if start == 0: mock: k (result::ok ("a\r",2))
        else if start == 2: mock: k (result::ok ("\nb",4))
        else: mock: k (result::ok ("",start))
    v -> v
mock: std::io::file::fold_lines p [] (\xs t -> xs + [t])"#;
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(
        script
            .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#"["a\r\n", "b"]"#]
    );
    let direct = lib
        .compile_script(src.replace("mock: std::io", "std::io").into())
        .unwrap();
    assert!(
        matches!(direct.run_with_host(&mut Vec::new(),100,Host::Unsupported),Err(RunError::Abort(e)) if e.contains("std::io::file::file"))
    );
    for bad in [r#"("a",2..)"#, r#"(false,2)"#, r#""bare""#] {
        assert!(
            lib.compile_script(src.replace(r#"("a\r",2)"#, bad).into())
                .is_err(),
            "{bad}"
        );
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[path = "script_file_chunks/bioc_files.rs"]
mod bioc_files;

#[cfg(not(target_arch = "wasm32"))]
#[path = "script_file_chunks/streaming_fit.rs"]
mod streaming_fit;

#[cfg(not(target_arch = "wasm32"))]
mod native {
    use super::*;
    use std::{
        fs,
        io::Write,
        path::PathBuf,
        sync::atomic::{AtomicUsize, Ordering},
    };

    struct Input(PathBuf);
    impl Drop for Input {
        fn drop(&mut self) {
            fs::remove_file(&self.0).unwrap();
        }
    }
    fn input(bytes: &[u8]) -> Input {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "yu-chunk-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        let mut file = fs::File::create_new(&path).unwrap();
        let input = Input(path);
        file.write_all(bytes).unwrap();
        input
    }

    fn run(bytes: &[u8], body: &str) -> (Vec<String>, Vec<u8>) {
        let input = input(bytes);
        let path = &input.0;
        let source =
            format!("my p = std::text::path::of_bytes (std::text::str::to_bytes {path:?})\n{body}");
        let image = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .unwrap();
        let mut out = Vec::new();
        (image.run(&mut out, 1000).unwrap(), out)
    }

    pub(super) fn run_files(
        image: &yu_core::effect::nominal::syntax::script::Script,
        data: &[&[u8]],
    ) -> Result<String, RunError> {
        run_files_with_options(image, data, &[], &[])
    }

    pub(super) fn run_files_with_options(
        image: &yu_core::effect::nominal::syntax::script::Script,
        data: &[&[u8]],
        before: &[&str],
        after: &[&str],
    ) -> Result<String, RunError> {
        let files: Vec<_> = data.iter().map(|bytes| input(bytes)).collect();
        let paths: Vec<_> = before
            .iter()
            .copied()
            .chain(files.iter().map(|file| file.0.to_str().unwrap()))
            .chain(after.iter().copied())
            .map(str::to_owned)
            .collect();
        let mut out = Vec::new();
        image.run_with_args(&mut out, 1000, Host::Native, &paths)?;
        Ok(String::from_utf8(out).unwrap())
    }

    #[test]
    fn grouped_file_example_checks_keys_filters_rows_and_updates_across_chunks() {
        let image = Prelude::standard()
            .unwrap()
            .compile_script(include_str!("../../../examples/16_grouped_file.yu").into())
            .unwrap();
        let run_file = |data: &[u8]| run_files(&image, &[data]);
        assert_eq!(
            run_file(include_bytes!("../../../examples/grouped-input.csv")).unwrap(),
            "(0, 1, 5001)\n(5, 2, 10100)\n(999, 1, 8000)\n(4, 23101)\n"
        );
        let text = "999,5000\r\n0,8001\n5,4999\n".repeat(3000) + "999,5001";
        assert_eq!(
            run_file(text.as_bytes()).unwrap(),
            "(0, 3000, 24003000)\n(999, 3001, 15005001)\n(6001, 39008001)\n"
        );
        assert_eq!(run_file(b"").unwrap(), "(0, 0)\n");
        for bad in ["x,123", "0,x", "1,2,3", "-1,0", "1000,5500", "42"] {
            assert!(
                matches!(run_file(bad.as_bytes()), Err(RunError::Abort(_))),
                "{bad}"
            );
        }
    }

    #[test]
    fn offsets_count_bytes_sizes_are_hints_and_only_eof_stalls() {
        let (values, _) = run(
            "🍎Aβ".as_bytes(),
            r#"my trial i n = catch std::io::file::read_chunk p i n:
    std::io::file::io_err::failed (path,msg), _ -> ("error",-1)
    v -> v
trial 0 1
trial 4 2
trial 5 1
trial 7 1
trial 100000000000000000000000 1
trial 0 100000000000000000000000
trial (-1) 1
trial 1 1
trial 0 0
trial 7 (-1)"#,
        );
        let error = r#"("error", -1)"#;
        assert_eq!(
            values,
            [
                r#"("🍎", 4)"#,
                r#"("A", 5)"#,
                r#"("β", 7)"#,
                r#"("", 7)"#,
                r#"("", 100000000000000000000000)"#,
                r#"("🍎Aβ", 7)"#,
                error,
                error,
                error,
                error
            ]
        );
    }

    #[test]
    fn line_contents_match_the_whole_file_including_empty_suffixes() {
        let split = format!(
            "{}\r\n{}🍎β\n\n終",
            "a".repeat(65535),
            "b".repeat(3 * 65536 - 2)
        );
        for text in ["", "\n\n", "\r\r\n", "no LF", &split] {
            let (values, _) = run(
                text.as_bytes(),
                r#"my save xs (t: str) = xs + [t]
std::io::file::fold_lines p [] save
(std::io::file::read_text p).lines.fold [] save"#,
            );
            assert_eq!(values[0], values[1]);
            if text.is_empty() {
                assert_eq!(values[0], r#"[""]"#);
            }
        }
    }

    #[test]
    fn invalid_input_preserves_complete_rows_and_can_be_skipped_by_exiting() {
        for data in [b"good\nbad\xff\nlater\n".as_slice(), b"good\nbad\xf0\x9f"] {
            let (values, output) = run(
                data,
                r#"my visit n line = {say line; n+1}
catch std::io::file::fold_lines p 0 visit:
    std::io::file::io_err::failed (path,msg), _ -> -1
    n -> n"#,
            );
            assert_eq!(values, ["-1"]);
            assert_eq!(output, b"good\n\n");
            let (values, _) = run(
                data,
                r#"act stop:
    our done: str -> never
catch std::io::file::fold_lines p "" (\a t -> stop::done t):
    stop::done t, _ -> t
    x -> x"#,
            );
            assert_eq!(values, [r#""good\n""#]);
        }
    }

    #[test]
    fn nested_nondet_fold_runs_on_the_default_test_stack() {
        let (values, _) = run(
            b"a\nb\n",
            r#"my visit (n, total) (line: str) =
    my weight = if n == 0: each [1,2] else: 0
    (n+1, total+line.len+weight)
(std::io::file::fold_lines p (0,0) visit).list"#,
        );
        assert_eq!(values, ["[(3, 5), (3, 6)]"]);
    }

    #[test]
    fn both_resumptions_continue_into_the_next_chunks() {
        let text = format!("a\n{}\nc\n", "b".repeat(140000));
        let (values, _) = run(
            text.as_bytes(),
            r#"act choice:
    our weight: () -> int
my visit n (line: str) = if n == 0: choice::weight() else: n+line.len
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 1) + both (k 2)
    n -> [n]
both: std::io::file::fold_lines p 0 visit"#,
        );
        assert_eq!(values, ["[140004, 140005]"]);
    }
}
