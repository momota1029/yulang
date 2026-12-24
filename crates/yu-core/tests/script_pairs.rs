#![cfg(feature = "syntax")]
//! .pairs is a contact table. Its rows are distinct from FASTQ mate pairs.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

const HEADER: &str = "## pairs format v1.0\n#chromsize: ax 12\n#chromsize: bx 18\n#columns: readID chrom1 pos1 chrom2 pos2 strand1 strand2 tag\n";
const ROWS: &str = "r1\tax\t1\tbx\t18\t+\t-\ta b\nr2\t!\t0\tax\t4\t-\t.\tv\n";

fn run(lib: &Prelude, text: &str, body: &str, error: Option<&str>) -> String {
    let program =
        format!("use std::bioc::pairs::*\nmy text = {text:?}\nmy src = pairs_text text\n{body}");
    let image = lib.compile_script(program.as_str().into()).unwrap();
    let mut out = Vec::new();
    let result = image.run_with_host(&mut out, 65536, Host::Preview);
    if let Some(expected) = error {
        assert!(
            matches!(result,Err(RunError::Abort(ref msg)) if msg.contains(expected)),
            "{result:?}"
        );
    } else {
        result.unwrap();
    }
    String::from_utf8(out).unwrap()
}

#[test]
fn preserve_both_name_conventions_positions_and_extra_fields() {
    let lib = Prelude::standard().unwrap();
    let inspect = r#"my d = parse_pairs text
my data:array contact_pair = d.records
say: (d.header.chromosomes,d.header.lengths,data[0].extra,data[1].mapped_pair)
my result = src.fold_pairs []: \a i r -> a+[(i,r.pos1,r.pos2)]
say: (result.rows,result.state)
src.print_pairs"#;
    let base = format!("{HEADER}{ROWS}");
    for table in [
        base.clone(),
        base.replace("chrom1", "chr1").replace("chrom2", "chr2"),
    ] {
        let text = table.trim_end_matches('\n').replace('\n', "\r\n");
        assert_eq!(
            run(&lib, &text, inspect, None),
            format!("([ax, bx], [12, 18], [a b], false)\n(2, [(0, 1, 18), (1, 0, 4)])\n{table}")
        );
    }
    assert_eq!(run(&lib, HEADER, "src.print_pairs", None), HEADER);
}

#[test]
fn accept_pairtools_optional_chromosome_sizes_without_inventing_bounds() {
    let lib = Prelude::standard().unwrap();
    let head =
        "## pairs format v1.0.0\n#columns: read_id chrom1 pos1 chrom2 pos2 strand1 strand2 tag\n";
    let text = format!("{head}{ROWS}");
    assert_eq!(
        run(&lib, &text, "say: src.read_pairs.records[0].pos2", None),
        "18\n"
    );
    run(
        &lib,
        &text.replace("bx\t18", "bx\t0"),
        "src.print_pairs",
        Some("out of bounds"),
    );
}

#[test]
fn validate_layout_width_and_each_endpoint_even_when_only_counting_rows() {
    let lib = Prelude::standard().unwrap();
    let text = format!("{HEADER}{ROWS}");
    for (input, message) in [
        (String::new(), "expected pairs format"),
        (ROWS.to_owned(), "expected pairs format"),
        (
            text.replace("chrom1 pos1", "pos1 chrom1"),
            "invalid pairs column order",
        ),
        (text.replace("bx 18", "ax 18"), "duplicate pairs chromosome"),
        (text.replace("tag\n", "strand1\n"), "duplicate pairs column"),
        (text.replace("bx\t18", "bx\t19"), "out of bounds on line 5"),
        (
            text.replace("ax\t4", "cx\t4"),
            "unknown pairs chromosome on line 6",
        ),
        (
            text.replace("!\t0", "!\t1"),
            "invalid unmapped pairs endpoint",
        ),
        (text.replace("\tv\n", "\n"), "wrong pairs field count"),
        (text.replace("\t+\t", "\tbad\t"), "invalid pairs strand"),
        (text.replace("\t18\t", "\t1.8\t"), "invalid pairs position"),
        (format!("{text}#metadata\n"), "late pairs header"),
    ] {
        run(
            &lib,
            &input,
            "say: (src.fold_pairs 0 (\\a i r -> a+1)).state",
            Some(message),
        );
    }
}

#[test]
fn gzip_handler_can_split_a_field_or_a_header() {
    let lib = Prelude::standard().unwrap();
    let src = r###"my path = std::text::path::of_bytes: std::text::str::to_bytes "in.pairs.gz"
my blocks = ["## pairs forma","t v1.0.0\r","\n#columns: readID chrom1 pos1 chrom2 pos2 strand1 strand2\nr1\tax\t4","5\tbx\t1\t+\t-",""]
my mock i (x:[read_stream] _) = catch x:
    read_stream::gzip p, k -> mock i: k 3
    read_stream::read id, k -> mock (i+1): k blocks[i]
    read_stream::close id, k -> k ()
my data = mock 0: (gzip_pairs path).read_pairs
say: (data.records[0].pos1,data.records[0].pos2)"###;
    assert_eq!(run(&lib, "", src, None), "(45, 1)\n");
}
