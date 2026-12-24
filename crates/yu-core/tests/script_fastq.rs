#![cfg(feature = "syntax")]
//! FASTQ record boundaries and typed reads, including in a preview with no I/O.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

fn preview(lib: &Prelude, source: &str, error: Option<&str>) -> String {
    let program = format!("use std::bioc::fastq::*\n{source}");
    let image = lib.compile_script(program.as_str().into()).unwrap();
    let mut out = Vec::new();
    let result = image.run_with_host(&mut out, 65536, Host::Preview);
    if let Some(expected) = error {
        assert!(
            matches!(result,Err(RunError::Abort(ref msg)) if msg.contains(expected)),
            "{source}\n{result:?}"
        );
    } else {
        result.unwrap();
    }
    String::from_utf8(out).unwrap()
}

#[test]
fn wrapped_quality_is_delimited_by_length_not_by_markers() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my input = fastq_text "@a/1 雪\r\nA\r\nC\r\n+a/1\r\n@\r\n+\r\n@b\t2\nN\n+b\t2\n~"
my rows:array fastq_record = input.read_fastq
my scores:array int = rows[0].fastq_phred33
say: (rows[0].fastq_id,rows[1].fastq_id,scores,rows[1].fastq_phred64)
std::io::console::print rows[0].format_fastq
std::io::console::print rows[1].format_fastq
input.print_fastq"#;
    let text = "@a/1 雪\nAC\n+a/1\n@+\n@b\t2\nN\n+b\t2\n~\n";
    assert_eq!(
        preview(&lib, source, None),
        format!("(a/1, b, [31, 10], [62])\n{text}{text}")
    );
}

#[test]
fn folds_accept_empty_initial_values_and_a_short_final_block() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my s = fastq_text "@a\nAA\n+\n~~\n@b\nT\n+\n?\n@c\nGG\n+\n@@"
say: s.fold_fastq nil: \a i r -> if i == 0: just r.header else: a
say: s.fold_fastq_blocks 2 []: \a i b -> a+[(i,builtin::length b,b[0].fastq_id)]
my empty = fastq_text ""
say: builtin::length: parse_fastq ""
say: empty.fold_fastq 7: \n i r -> n+1
say: empty.fold_fastq_blocks 1 9: \n i rs -> n+1"#;
    assert_eq!(
        preview(&lib, source, None),
        "just \"a\"\n[(0, 2, a), (2, 1, c)]\n0\n7\n9\n"
    );
}

#[test]
fn interleaved_pairs_need_consistent_labels_order_and_complete_pairs() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my txt = "@r/1 n\nAC\n+\n!@\n@r/2\nNA\n+\n+#\n@item 1:N:0:X\nA\n+\n@\n@item 2:N:0:X\nT\n+\n+"
my step a i (p:fastq_pair) = a+[(i,p.id,p.first.sequence,p.second.quality)]
say: (fastq_text txt).fold_fastq_pairs [] step"#;
    assert_eq!(
        preview(&lib, source, None),
        "[(0, r, AC, +#), (1, item, A, +)]\n"
    );
    for (names, message) in [
        (&["x/1", "y/2"][..], "different FASTQ pair IDs"),
        (&["x/2", "x/1"], "expected FASTQ mate 1"),
        (&["x/1", "x/1"], "expected FASTQ mate 2"),
        (&["x/1", "x/2 1:N:0:X"], "expected FASTQ mate 2"),
        (&["x", "x"], "explicit mate labels"),
        (&["x/1"], "missing second FASTQ mate"),
    ] {
        let input: String = names
            .iter()
            .map(|name| format!("@{name}\nA\n+\nI\n"))
            .collect();
        let src = format!("say: (fastq_text {input:?}).fold_fastq_pairs 0: \\a i pair -> a+1");
        assert_eq!(preview(&lib, &src, Some(message)), "");
    }
}

#[test]
fn separate_files_keep_order_headers_and_empty_fold_states() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my a = fastq_text "@a/1 hello\nAC\n+a/1\n@\n+\n@b 1:N:0:0\nN\n+\n!"
my b = fastq_text "@a/2\nN\n+\nI\n@b 2:N:0:0\r\nN\nN\n+\n+\n@"
my add state i (p:fastq_pair) = state+[(i,p.id,p.first.sequence,p.second.quality)]
say: a.fold_fastq_mates b [] add
print_fastq_mates a b
my e = fastq_text ""
say: e.fold_fastq_mates e 42: \state i p -> state+1
say: e.fold_fastq_mates e []: \state i p -> state+[p.id]
e.print_fastq_mates e"#;
    assert_eq!(
        preview(&lib, source, None),
        concat!(
            "[(0, a, AC, I), (1, b, N, +@)]\n",
            "@a/1 hello\nAC\n+a/1\n@+\n@a/2\nN\n+\nI\n",
            "@b 1:N:0:0\nN\n+\n!\n@b 2:N:0:0\nNN\n+\n+@\n",
            "42\n[]\n"
        )
    );
    assert_eq!(
        preview(
            &lib,
            r#"my e = fastq_text ""
my a = fastq_text "@a/1\nN\n+\n!"
my b = fastq_text "@a/2\nT\n+\n+"
my first left right = fold_fastq_mates nil (\t i pair -> if i == 0: just pair.id else: t) left right
say: first e e
say: first a b"#,
            None
        ),
        "nil\njust \"a\"\n"
    );
}

#[test]
fn separate_sources_have_independent_line_fragments_and_both_reach_eof() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my path = std::text::path::of_bytes: std::text::str::to_bytes "fixture"
my xs = ["@a/1 hello\nAC\n+a/1\n@\n+\n@b"," 1:N:0:0\nN\n+\n!",""]
my ys = ["@a/2\nN","\n+","\nI\n@b 2:N:0:0\r","\nN\nN\n+\n+\n@",""]
my mock i j (x:[read_stream] _) = catch x:
    read_stream::gzip path, k -> mock i j: k 1
    read_stream::sra path, k -> mock i j: k 2
    read_stream::read id, k ->
        if id == 1: mock (i+1) j: k xs[i]
        else: mock i (j+1): k ys[j]
    read_stream::close id, k ->
        say: (id,i,j)
        mock i j: k ()
my add state i (p:fastq_pair) = state+[(i,p.id,p.first.sequence,p.second.quality)]
say: mock 0 0: (gzip_fastq path).fold_fastq_mates (sra_file path) [] add"#;
    assert_eq!(
        preview(&lib, source, None),
        "(1, 3, 5)\n(2, 3, 5)\n[(0, a, AC, I), (1, b, N, +@)]\n"
    );
}

#[test]
fn separate_files_reject_mismatches_and_an_unconsumed_suffix() {
    let lib = Prelude::standard().unwrap();
    let first = "@x/1\nA\n+\nI\n";
    let second = "@x/2\nN\n+\n@\n";
    for (left, right, message) in [
        (first, "", "missing second FASTQ mate at pair 1"),
        ("", second, "missing first FASTQ mate at pair 1"),
        (first, "@y/2\nA\n+\nI", "different FASTQ pair IDs"),
        (second, first, "expected FASTQ mate 1"),
        (first, first, "expected FASTQ mate 2"),
        (first, "@x/2 1:N:0:0\nA\n+\n!", "expected FASTQ mate 2"),
        (first, "@x\nN\n+\n+", "explicit mate labels"),
        (first, "@x/2\nNN\n+\n!", "incomplete second FASTQ record 1"),
        (first, "@x/2\nN\n+\n!!", "too many FASTQ scores"),
        (
            first,
            "@x/2\nN\n+\n!\n@trailing",
            "incomplete second FASTQ record 2",
        ),
        (first, "@x/2\nN\n+\n!\n\n", "expected FASTQ @ at record 2"),
        (
            first,
            "@x/2\nN\n+\n!\n@z/2\nA\n+\n@",
            "missing first FASTQ mate at pair 2",
        ),
    ] {
        let src = format!(
            "my a = fastq_text {left:?}\nmy b = fastq_text {right:?}\nsay: a.fold_fastq_mates b 0: \\n i pair -> n+1"
        );
        assert_eq!(preview(&lib, &src, Some(message)), "");
    }
}

#[test]
fn read_stream_fragments_do_not_define_fastq_lines() {
    let lib = Prelude::standard().unwrap();
    let mock = r#"my p = std::text::path::of_bytes: std::text::str::to_bytes "fixture"
my parts = ["@alpha\r","\nA\nT\n+\n@","+\n@beta\nN\n+\n~",""]
my mock i (x:[read_stream] _) = catch x:
    read_stream::gzip path, k -> mock i: k 1
    read_stream::sra path, k -> mock i: k 2
    read_stream::read id, k -> mock (i+1): k parts[i]
    read_stream::close id, k -> k ()
my input = gzip_fastq p
my data = mock 0: input.read_fastq
say: (data[0].header,data[0].quality,data[1].sequence,data[1].quality)"#;
    for constructor in ["gzip_fastq", "sra_file"] {
        assert_eq!(
            preview(&lib, &mock.replace("gzip_fastq", constructor), None),
            "(alpha, @+, N, ~)\n"
        );
    }
}

#[test]
fn reject_malformed_records_without_trimming_or_skipping_them() {
    let lib = Prelude::standard().unwrap();
    for (input, message) in [
        ("\n", "expected FASTQ @"),
        ("@ name\nAA\n+\n@@", "invalid FASTQ header"),
        ("@a\n+\n", "missing FASTQ sequence"),
        ("@a\nA\n+b\n!", "mismatched FASTQ + header"),
        ("@a\nA\n+\n!!", "too many FASTQ scores"),
        ("@a\nAA\n+\n! ", "invalid FASTQ character"),
        ("@a\nA\tG\n+\n!!!", "invalid FASTQ character"),
        ("@a\nA\n+\nあ", "invalid FASTQ character"),
        ("@a\nAC\n@b\n+\n!!", "invalid FASTQ sequence"),
        ("@a\nA\n+\n!\n@b\nAAA\n+\n@+", "incomplete FASTQ record 2"),
        ("@a\nA\n+\n!\n\n", "expected FASTQ @ at record 2"),
    ] {
        let src = format!("say: builtin::length: parse_fastq {input:?}");
        assert_eq!(preview(&lib, &src, Some(message)), "");
    }
}

#[test]
fn every_printable_score_is_checked_inside_the_bundled_reader() {
    let lib = Prelude::standard().unwrap();
    let source = r#"my text = builtin::bytes_to_utf8_lossy: (33..126).map: \i -> i
my line = "@name\n"+"N".repeat(94)+"\n+\n"+text
my r = (parse_fastq line)[0]
my q = r.fastq_phred33
say: (r.quality == text,q[0],q[93],r.format_fastq == line+"\n")"#;
    assert_eq!(preview(&lib, source, None), "(true, 0, 93, true)\n");
    let bad = "use std::bioc::fastq::*\nsay: builtin::str_graphic_width \"X\"";
    assert!(lib.compile_script(bad.into()).is_err());
}

#[test]
fn public_format_and_score_operations_check_the_requested_contract() {
    let lib = Prelude::standard().unwrap();
    for (src, message) in [
        (
            r#"say: (parse_fastq "@a\nX\n+\n!")[0].fastq_phred64"#,
            "Phred+64",
        ),
        (
            r#"my r = fastq_record {header:"a",sequence:"AC",plus:"",quality:"!"}
say r.format_fastq"#,
            "lengths differ",
        ),
        (
            r#"my r = fastq_record {header:"a\r\nb",sequence:"AC",plus:"",quality:"@@"}
say r.format_fastq"#,
            "invalid FASTQ header",
        ),
        (
            r#"my path = std::text::path::of_bytes: std::text::str::to_bytes "no input"
say: (sra_file path).fold_fastq_blocks 0 0: \a i b -> a+1"#,
            "nonpositive FASTQ block size",
        ),
    ] {
        assert_eq!(preview(&lib, src, Some(message)), "");
    }
}
